"""Check that BP1 and both principal-ideal tests can miss BP3 on 15 elements."""

from functools import reduce
from itertools import product

# A nonzero path records endpoints and its first and last colors.
# Use -1 for empty paths, 0 for red and 1 for blue.
E, F = (0, 0, -1, -1), (1, 1, -1, -1)
Q, R = (0, 1, 0, 0), (1, 0, 0, 0)
S, T = (0, 1, 1, 1), (1, 0, 1, 1)


def multiply(a, b):
    if a == 0 or b == 0 or a[1] != b[0]:
        return 0
    if a[2] == -1:
        return b
    if b[2] == -1:
        return a
    if a[3] != b[2] and not (a[3] == 0 and b[2] == 1 and b[0] == 0):
        return 0
    return (a[0], b[1], a[2], b[3])


def path(*parts):
    return reduce(multiply, parts)


def omega(x):
    # All squares are idempotent here, checked below.
    return multiply(x, x)


def bp3_failure(elements):
    idem = [e for e in elements if omega(e) == e]
    for e, f in product(idem, repeat=2):
        # Replace q,s by e q f, e s f, and r,t by f r e, f t e.
        outgoing = {path(e, x, f) for x in elements}
        incoming = {path(f, x, e) for x in elements}
        for q, r, s, t in product(outgoing, incoming, outgoing, incoming):
            a, b = omega(path(q, r)), omega(path(s, t))
            if path(a, b) != path(a, q, t, b):
                return e, f, q, r, s, t
    return None


def check():
    elements = {E, F, Q, R, S, T}
    while True:
        new = {multiply(a, b) for a, b in product(elements, repeat=2)}
        if new <= elements:
            break
        elements |= new
    assert len(elements) == 15
    for a, b, c in product(elements, repeat=3):
        assert path(a, b, c) == multiply(a, multiply(b, c))
    assert all(omega(omega(x)) == omega(x) for x in elements)
    failure = bp3_failure(elements)
    assert failure is not None
    for omitted, generator in [(E, F), (F, E)]:
        ideal = elements - {omitted}
        assert ideal == {path(a, generator, b) for a, b in product(elements, repeat=2)}
        assert all(multiply(a, b) in ideal for a, b in product(ideal, repeat=2))
        assert bp3_failure(ideal) is None
    for e, s, t in product(elements, repeat=3):
        if omega(e) == e:
            u = path(e, s, e, t, e)
            a = omega(u)
            assert path(a, u) == path(a, t, a)
    print("Verified BP1 on all 15 elements and BP3 on each proper principal ideal.")
    print("Global BP3 failure", failure)


if __name__ == "__main__":
    check()
