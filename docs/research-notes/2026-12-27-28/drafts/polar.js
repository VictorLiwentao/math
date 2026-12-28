"use strict";
const B=1n<<64n, Q=B*B, H=B/2n;
const min=(x,y)=>x<y?x:y, max=(x,y)=>x>y?x:y;
function check(x,m="certificate failure"){if(!x)throw Error(m)}
const X=[0n];
for(let j=0n;j<55n;j++)for(let i=256n;i<512n;i++)X.push(i<<j);
X.push(H);
const N=X.length-1;
const lo=X[1];
check(N===14081 && lo===(1n<<8n));
function pos(y){
  let w=min(y,Q-y),a=0,b=N;
  while(b>a+1){let c=(a+b)>>1;if(X[c]*B<=w)a=c;else b=c}
  return [a,(w-X[a]*B)*(B/(X[a+1]-X[a]))];
}
const paths=X.map(x=>[pos(x*x),pos((B-x)*(B-x))]);
let F=X.map(x=>x*(B-x));
function read([i,v]){return Q*F[i]+v*(F[i+1]-F[i])}
for(let j=0;j<120;j++)F=paths.map(([a,b])=>(read(a)+read(b))/Q);
const f=y=>read(pos(y));
const S=F.slice(1).map((z,i)=>(z-F[i])*(B/(X[i+1]-X[i])));
check(S[N-1]>0n);
for(let i=1;i<N;i++)check(S[i-1]>=S[i],"concavity");
function slopes(y){
 let [i,v]=pos(y);
 if(2n*y===Q)return [S[N-1],-S[N-1]];
 let l=(v===0n && i)?S[i-1]:S[i],r=S[i];
 return 2n*y<Q?[l,r]:[-r,-l];
}
function cost(l,r,d){
 let a=slopes(l)[0],b=slopes(r)[1];
 check(a>=b);
 let low=max(a,-b)*d*d;
 return [low,low+(a-b)*(r-l)];
}
for(let i=1;i<N;i++){
 let a=X[i],b=X[i+1],d=b-a;
 let [l,h]=cost(a*a,b*b,d),[t,u]=cost((B-b)**2n,(B-a)**2n,d);
 for(let j of [i,i+1]){
  let g=read(paths[j][0])+read(paths[j][1]);
  check((4n*g-l-t)*1000000n>=826030n*8n*Q*F[j],"lower "+i);
  check((4n*g+h+u)*1000000n<=826037n*8n*Q*F[j],"upper "+i);
 }
}
check(1000000n*F[257]>=1652060n*F[1]);
check(1000000n*F[257]<=1652074n*F[1]);
for(let i=1;X[i]<=(B>>20n);i++)check(100n*F[i+256]>=164n*F[i]);
const D=1000000000000n;
const up=(x,y)=>(x+y-1n)/y; // nonnegative numerator, positive denominator
function partial(w){
  let a=w-B,b=w+B,t=a,u=b,s=0n;
  for(let j=1n;j<=29n;j+=2n){s+=2n*D*t/(j*u);t*=a*a;u*=b*b}
  return s;
}
const l2=partial(2n*B);
check(l2>693147180500n&&l2+16n<693147180600n);
function logLo(t){
 let k=0n;
 while(t<B){t*=2n;k++}
 return partial(t)-k*(l2+16n);
}
function side(a,b,fl,fh,m){
 let l=a*a,r=b*b,fy=f(l),gz=f(r);
 let pl=D*min(fy,gz)/(2n*fh);
 let ph=up(D*(2n*l<=Q&&Q<=2n*r?Q*F[N]:max(fy,gz)),2n*fl);
 let m2=2n*l<=Q&&Q<=2n*r?Q*Q/4n:max(l*(Q-l),r*(Q-r));
 let A=(logLo(2n*a)+2n*m-2n*up(D*m2,Q*Q));
 return [(A>=0n?pl:ph)*A, ph];
}
let tested=0;
function interval(a,b){
 let fl=min(f(a*B),f(b*B)),fh=max(f(a*B),f(b*B));
 let m=D*min(a*(B-a),b*(B-b))/Q;
 let [low1,p]=side(a,b,fl,fh,m),[low2,q]=side(B-b,B-a,fl,fh,m);
 let L=p*up(161n*D*(B-a),100n*B)+q*(up(54n*D*b,5n*B)-logLo(B-b));
 check((low1+low2-D*D/25n)*1140n*m*D>=L*L,"central "+a);
 tested++;
}
for(let i=1;i<N;i++)if(X[i]>=(B>>20n)){
 let a=X[i],b=X[i+1];
 interval(a,b);interval(B-b,B-a);
}
check(tested===9728);
check(826039n**3627n*2n**1000n<1000000n**3627n);
check(826080n**36275n*2n**10000n>1000000n**36275n);
console.log("Passed", N-1, "transfer intervals and", tested, "interior intervals");
