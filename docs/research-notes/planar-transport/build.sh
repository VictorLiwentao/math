#!/bin/sh
set -eu
export SOURCE_DATE_EPOCH=1798156800
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex > build.log
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex >> build.log
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode area.tex > area-build.log
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode area.tex >> area-build.log
