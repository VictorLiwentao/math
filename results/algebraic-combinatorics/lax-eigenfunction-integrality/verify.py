"""Independent symbolic projector check for Mickler–Moll integrality (SymPy)."""
from collections import defaultdict
from sympy import ZZ

R = ZZ.poly_ring("alpha")
alpha, = R.gens
zero, one = R.zero, R.one


def partitions(n, ceiling=None):
    if n == 0:
        yield ()
    for i in range(1, min(n, n if ceiling is None else ceiling) + 1):
        for tail in partitions(n-i, i):
            yield (i,) + tail


def cleaned(values):
    return {k:v for k, v in values.items() if v}


def shifted(operator, vector, eigenvalue):
    result = defaultdict(lambda: zero, operator(vector))
    for key, value in vector.items():
        result[key] -= eigenvalue*value
    return cleaned(result)


def twice_jack_operator(vector):
    out = defaultdict(lambda: zero)
    for parts, v in vector.items():
        for i, a in enumerate(parts):
            rest = parts[:i] + parts[i+1:]
            out[parts] += (alpha-one)*a*(a-1)*v
            for j in range(1, a):
                key = tuple(sorted(rest + (j, a-j), reverse=True))
                out[key] += a*v
            for j in range(i):
                b = parts[j]
                joined = parts[:j]+parts[j+1:i]+parts[i+1:]+(a+b,)
                out[tuple(sorted(joined, reverse=True))] += 2*alpha*a*b*v
    return cleaned(out)


def lax_operator(vector):
    out = defaultdict(lambda: zero)
    for (d, parts), v in vector.items():
        out[d, parts] += (alpha-one)*d*v
        for j in range(1, d+1):
            out[d-j, tuple(sorted(parts+(j,), reverse=True))] += v
        for i, j in enumerate(parts):
            out[d+j, parts[:i]+parts[i+1:]] += alpha*j*v
    return cleaned(out)


def eigenvalue(shape):
    return sum((alpha*j-i for i, row in enumerate(shape) for j in range(row)), zero)


def verify(maximum):
    cases = 0
    for n in range(maximum+1):
        shapes = list(partitions(n))
        all_ones = (1,)*n
        for shape in shapes:
            v = {all_ones: one}
            for other in shapes:
                if shape != other:
                    assert eigenvalue(shape) != eigenvalue(other)
                    v = shifted(twice_jack_operator, v, 2*eigenvalue(other))
            scale = v[all_ones]
            jack = {p:R.exquo(c,scale) for p,c in v.items()}
            contents = [alpha*row-i for i,row in enumerate(shape+(0,))
                        if i==0 or shape[i-1]>row]
            for content in contents:
                vec = {(0,p):c for p,c in jack.items()}
                for other in contents:
                    if other != content:
                        vec = shifted(lax_operator, vec, other)
                scale = vec[0,all_ones]
                # Exact division in Z[alpha] fails if a coefficient has a
                # residual rational denominator.
                vec = {key:R.exquo(c,scale) for key,c in vec.items()}
                assert not shifted(lax_operator,vec,content)
                assert {p:c for (l,p),c in vec.items() if l==0} == jack
                assert all(c.degree() <= n-len(p) for (l,p),c in vec.items())
                cases += 1
    print(f"{cases} eigenfunctions verified through degree {maximum} over Z[alpha]")


if __name__=="__main__":
    verify(5)
