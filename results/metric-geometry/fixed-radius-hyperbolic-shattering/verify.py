"""Check the bipartite incidence distances used in the surface construction."""
from collections import deque


def distances(graph, source):
    found = {source: 0}
    pending = deque([source])
    while pending:
        vertex = pending.popleft()
        for neighbor in graph[vertex]:
            if neighbor not in found:
                found[neighbor] = found[vertex] + 1
                pending.append(neighbor)
    return found


def check(n):
    probes = [('probe', i) for i in range(n)]
    dummy = ('dummy', 0)
    graph = {vertex: [] for vertex in [*probes, dummy]}
    for subset in range(2**n):
        site = ('site', subset)
        graph[site] = [dummy] + [v for i, v in enumerate(probes) if subset >> i & 1]
        for vertex in graph[site]:
            graph[vertex].append(site)
    for subset in range(2**n):
        lengths = distances(graph, ('site', subset))
        for i, probe in enumerate(probes):
            assert lengths[probe] == (1 if subset >> i & 1 else 3)
    return n * 2**n


print(f"Verified {sum(check(n) for n in range(1, 9))} site-to-probe distances.")
