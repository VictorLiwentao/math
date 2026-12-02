"""Compare Coulter–Do's matching recursion with Jack orthogonalization, exactly."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import factorial, prod


def partitions(n, ceiling=None):
    if n == 0:
        yield ()
    for head in range(1, min(n, n if ceiling is None else ceiling) + 1):
        for rest in partitions(n - head, head):
            yield (head,) + rest


def set_partitions(items):
    if not items:
        yield ()
        return
    first, *rest = items
    for blocks in set_partitions(rest):
        yield ((first,),) + blocks
        for j in range(len(blocks)):
            yield blocks[:j] + ((first,) + blocks[j],) + blocks[j + 1:]


def unpointed_classes(k, alpha):
    shapes = sorted(partitions(k))
    weights = {s: alpha**len(s) * prod(j**m * factorial(m)
                                       for j, m in Counter(s).items()) for s in shapes}

    def dot(left, right):
        return sum(left[i] * right[i] * weights[s] for i, s in enumerate(shapes))

    orthogonal = []
    classes = {}
    for shape in shapes:
        # Möbius inversion over set partitions expresses the monomial
        # symmetric function in the power-sum basis.
        coeff = Counter()
        for blocks in set_partitions(list(range(len(shape)))):
            powers = tuple(sorted((sum(shape[i] for i in block) for block in blocks),
                                  reverse=True))
            coeff[powers] += prod((-1)**(len(block)-1) * factorial(len(block)-1)
                                  for block in blocks)
        dup = prod(factorial(m) for m in Counter(shape).values())
        v = [Q(coeff[s], dup) for s in shapes]
        for u, norm in orthogonal:
            multiplier = dot(v, u) / norm
            v = [x - multiplier * y for x, y in zip(v, u)]
        # Lexicographic order refines dominance. Integral Jack normalization
        # is the coefficient 1 at the power sum p_1^k.
        normalization = v[shapes.index((1,) * k)]
        v = [x / normalization for x in v]
        norm = dot(v, v)
        orthogonal.append((v, norm))
        classes[shape] = {s: weights[s]*v[i]/norm for i, s in enumerate(shapes)}
    return classes


def matching_pairs(labels):
    if not labels:
        yield ()
        return
    for j in range(1, len(labels)):
        for tail in matching_pairs(labels[1:j] + labels[j+1:]):
            yield ((labels[0], labels[j]),) + tail


def describe(pairs):
    partners = {}
    for a, b in pairs:
        partners[a] = b
        partners[b] = a
    signs = {}
    sizes = []
    for maximum in reversed(range(len(partners))):
        if maximum in signs:
            continue
        x = maximum
        length = 0
        while x not in signs:
            signs[x] = 1
            signs[x ^ 1] = -1
            x = partners[x ^ 1]
            length += 1
        sizes.append(length)
    return signs, tuple(sorted(sizes, reverse=True))


def transposed(pairs, a, pivot):
    def act(x):
        return pivot if x == a else a if x == pivot else x
    return tuple(sorted(tuple(sorted((act(x), act(y)))) for x, y in pairs))


def check(alpha, through):
    old = {(): {(): Q(1)}}
    checked = 0
    for k in range(1, through + 1):
        matchings = list(matching_pairs(tuple(range(2*k))))
        pivot = 2*k - 2
        moves = {}
        types = {}
        for m in matchings:
            signs, types[m] = describe(m)
            moves[m] = [(transposed(m, a, pivot), 1 if signs[a] == signs[pivot]
                         else alpha - 1) for a in range(pivot)]
        class_sums = defaultdict(lambda: defaultdict(Q))
        for parent, vector in old.items():
            extended = {m + ((pivot, pivot+1),): coeff for m, coeff in vector.items()}
            children = []
            for row, col in enumerate(parent + (0,)):
                if row and col == parent[row-1]:
                    continue
                child = list(parent) + ([0] if row == len(parent) else [])
                child[row] += 1
                children.append((tuple(child), alpha*col - row))
            for child, content in children:
                v = extended
                for other, c in children:
                    if other == child:
                        continue
                    v = {m: (sum(w*v.get(pre, 0) for pre, w in moves[m])
                             - c*v.get(m, 0))/(content-c) for m in matchings}
                for m, value in v.items():
                    class_sums[child][m] += value
        expected = unpointed_classes(k, alpha)
        for shape in expected:
            for m in matchings:
                assert class_sums[shape][m] == expected[shape][types[m]], (alpha,k,shape,m)
                checked += 1
        old = class_sums
    print(f"alpha={alpha}, through rank {through}: {checked} exact coefficient comparisons")


if __name__ == '__main__':
    check(Q(3), 5)
    check(Q(3, 2), 5)
