#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798243200
pandoc potential.md -o potential.pdf -V geometry:margin=1in -V fontsize=11pt -V colorlinks=true
