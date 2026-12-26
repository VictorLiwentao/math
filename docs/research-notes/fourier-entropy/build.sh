#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798243200
pandoc paper.md -o paper.pdf -V geometry:margin=1in -V fontsize=11pt -V colorlinks=true
sh addendum/build.sh
