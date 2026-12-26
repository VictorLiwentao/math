#!/bin/sh
# Rebuild in a fresh temporary directory without changing the delivered files.
set -eu
cd "$(dirname "$0")"
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
python3 check.py > "$tmpdir/checks.txt"
diff -u checks.txt "$tmpdir/checks.txt"
cat "$tmpdir/checks.txt"
for name in paper alternative/sequence
do
    file="$(basename "$name")"
    cp "$name.tex" "$tmpdir/"
    (
        cd "$tmpdir"
        pdflatex -interaction=nonstopmode -halt-on-error "$file.tex" > /dev/null
        pdflatex -interaction=nonstopmode -halt-on-error "$file.tex" > /dev/null
        pdflatex -interaction=nonstopmode -halt-on-error "$file.tex" > /dev/null
        if grep -E 'undefined references|Citation .* undefined|Reference .* undefined|Overfull' "$file.log"
        then
            exit 1
        fi
    )
    if cmp -s "$name.pdf" "$tmpdir/$file.pdf"
    then
        echo "Byte-identical rebuild for $name.pdf"
    else
        echo "PDF bytes differ for $name.pdf, checking extracted text"
        pdftotext -layout "$name.pdf" "$tmpdir/old.txt"
        pdftotext -layout "$tmpdir/$file.pdf" "$tmpdir/new.txt"
        diff -u "$tmpdir/old.txt" "$tmpdir/new.txt"
        echo "Extracted text identical for $name.pdf"
    fi
done
