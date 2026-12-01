"""Check binary conditional type counts by direct enumeration."""
from collections import Counter
from math import comb


def main():
    tables_checked = 0
    for length in range(1, 8):
        words = range(1 << length)
        counts = Counter()
        for source in words:
            for target in words:
                counts[source.bit_count(), target.bit_count(), (source & target).bit_count()] += 1
        for (source_ones, target_ones, common), count in counts.items():
            targets_per_source = comb(source_ones, common) * comb(length - source_ones, target_ones - common)
            sources_per_target = comb(target_ones, common) * comb(length - target_ones, source_ones - common)
            assert count == comb(length, source_ones) * targets_per_source
            assert count == comb(length, target_ones) * sources_per_target
            tables_checked += 1
    print(f"Checked both conditional type counts for {tables_checked} binary tables.")


if __name__ == "__main__":
    main()
