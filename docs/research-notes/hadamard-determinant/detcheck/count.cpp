// Absolute-determinant distribution of labelled sign matrices, orders 1 through 8.
// Uses direct row-subset enumeration modulo permutations of the interior columns.
// Build with g++ -std=c++17 -O3 -Wall -Wextra count.cpp -o count
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
using Row = int;
using Minors = std::array<int,128>;
using Triple = std::array<Row,3>;

int bits(int x) { return __builtin_popcount((unsigned)x); }
int factorial(int x) { return x < 2 ? 1 : x * factorial(x-1); }
int choose(int n,int k) { return factorial(n)/factorial(k)/factorial(n-k); }
std::string decimal(u128 z) {
    if (!z) return "0";
    std::string s;
    while (z) { s.push_back('0'+int(z%10)); z/=10; }
    std::reverse(s.begin(),s.end());
    return s;
}

struct Orbit {
    Triple rows;
    int size = 0;
};

class Enumeration {
    const int m, all, order_factor;
    std::vector<int> sets[8];
    std::vector<Row> candidates;
    int threshold=0, tied_prefix=0;
    u64 weight[8]{};
    // Histogram counts ordered binary m by m matrices.
    std::array<u64,512> counts{};

    // Canonical unordered triple up to interior column permutations.
    // Each 4-bit digit records the multiplicity of one column pattern.
    u64 key(Triple rows) const {
        u64 best = UINT64_MAX;
        do {
            u64 hist=0;
            for (int j=0; j<m; ++j) {
                int v=((rows[0]>>j)&1)+2*((rows[1]>>j)&1)+4*((rows[2]>>j)&1);
                hist += u64(1)<<(4*v);
            }
            best=std::min(best,hist);
        } while (std::next_permutation(rows.begin(),rows.end()));
        return best;
    }

    // After appending row r, compute every maximal minor by last-row expansion.
    bool append(const Minors& previous,int height, Row r, Minors& out) const {
        bool any=false;
        for (int mask:sets[height+1]) {
            int det=0;
            for (int s=mask&r; s; s&=s-1) {
                int bit=s&-s;
                int v=previous[mask^bit];
                det += (bits(mask & ~(bit+bit-1))&1) ? -v : v;
            }
            out[mask]=det;
            any|=(det!=0);
        }
        return any;
    }

    void extend(const Minors& prev,int height,int start,int tied_suffix) {
        if (height==m) {
            auto d=std::abs(prev[all]);
            assert(d<(int)counts.size());
            counts[d]+=weight[tied_suffix];
            return;
        }
        const int limit=(int)candidates.size()-(m-height);
        if (height==m-1) {
            // Precompute the determinant of every possible final row.
            Minors dots;
            dots[0]=0;
            for(int bit=1;bit<=all;bit*=2) {
                int v=prev[all^bit];
                if (bits(all & ~(bit+bit-1))&1) v=-v;
                for(int mask=0;mask<bit;++mask) dots[mask+bit]=dots[mask]+v;
            }
            for(int i=start;i<=limit;++i) {
                int r=candidates[i], d=std::abs(dots[r]);
                assert(d<(int)counts.size());
                counts[d]+=weight[tied_suffix+(bits(r)==threshold)];
            }
            return;
        }
        Minors next;
        for(int i=start;i<=limit;++i) {
            int r=candidates[i];
            if (append(prev,height,r,next)) {
                extend(next,height+1,i+1,tied_suffix+(bits(r)==threshold));
            } else {
                // All completions have determinant zero. Count by the number
                // of additional rows of threshold weight in this suffix.
                int t=0, h=0;
                for (int j=i+1;j<(int)candidates.size();++j)
                    (bits(candidates[j])==threshold?t:h)++;
                int left=m-height-1;
                for(int q=0;q<=left;++q) {
                    if(q<=t && left-q<=h)
                        counts[0]+=weight[tied_suffix+(bits(r)==threshold)+q]*
                                  binom(t,q)*binom(h,left-q);
                }
            }
        }
    }
    static u64 binom(int a,int b) {
        u64 z=1;
        for(int i=1;i<=b;++i) z=z*(a+1-i)/i;
        return z;
    }
public:
    explicit Enumeration(int dim) : m(dim),all((1<<m)-1),order_factor(factorial(m)) {
        for (int i=0;i<=all;++i) sets[bits(i)].push_back(i);
    }
    void run() {
        Minors initial{};
        initial[0]=1;
        if(m<3) {
            for(int i=1;i<=all;++i) candidates.push_back(i);
            weight[0]=order_factor;
            extend(initial,0,0,0);
        } else {
            std::map<u64,Orbit> classes;
            for(int a=1;a<=all;++a)
                for(int b=a+1;b<=all;++b)
                    for(int c=b+1;c<=all;++c) {
                        Triple triple{a,b,c};
                        auto& orbit=classes[key(triple)];
                        orbit.rows=triple;
                        ++orbit.size;
                    }
            for (const auto& entry:classes) {
                const Orbit& orbit=entry.second;
                threshold=0;
                for(int r:orbit.rows) threshold=std::max(threshold,bits(r));
                tied_prefix=0;
                for(int r:orbit.rows) tied_prefix+=bits(r)==threshold;
                candidates.clear();
                for(int i=1;i<=all;++i)
                    if(bits(i)>=threshold &&
                       std::find(orbit.rows.begin(),orbit.rows.end(),i)==orbit.rows.end())
                        candidates.push_back(i);
                for(int j=0;j<=m-3;++j)
                    weight[j]=u64(orbit.size)*order_factor/choose(tied_prefix+j,tied_prefix);
                Minors v1,v2,v3;
                append(initial,0,orbit.rows[0],v1);
                append(v1,1,orbit.rows[1],v2);
                append(v2,2,orbit.rows[2],v3);
                extend(v3,3,0,0);
            }
            std::cerr<<"n="<<m+1<<" unordered triple classes="<<classes.size()<<'\n';
        }
        // Verify the combinatorial weights independently before restoring all
        // ordered matrices having zero or repeated rows. Those are singular.
        u64 distinct=1;
        for(int i=0;i<m;++i) distinct*=all-i;
        assert(std::accumulate(counts.begin(),counts.end(),u64(0))==distinct);
        counts[0]+=(u64(1)<<(m*m))-distinct;
        const int n=m+1;
        const u64 sign_factor=u64(1)<<(2*n-1);
        u128 total=0,second=0;
        for (int d=0;d<(int)counts.size();++d) {
            if (!counts[d]) continue;
            const u64 abs_det=u64(d)<<m;
            u64 norm_pos=0,norm_neg=0;
            if(d) {
                if(m==0) norm_pos=counts[d];
                else if(m==1) norm_neg=counts[d];
                else { assert(counts[d]%2==0); norm_pos=norm_neg=counts[d]/2; }
            }
            u128 full=u128(sign_factor)*counts[d];
            u128 full_each=d?full/2:0;
            total+=full;
            second+=full*abs_det*abs_det;
            std::cout<<n<<','<<abs_det<<','<<counts[d]<<','<<norm_pos<<','<<norm_neg
                     <<','<<decimal(full)<<','<<decimal(full_each)<<','<<decimal(full_each)<<'\n';
        }
        assert(total==(u128(1)<<(n*n)));
        assert(second==total*factorial(n));
        std::cout.flush();
    }
};

int main() {
    std::cout<<"n,abs_det,normalized,normalized_positive,normalized_negative,labelled,labelled_positive,labelled_negative\n";
    for(int m=0;m<=7;++m) Enumeration(m).run();
}
