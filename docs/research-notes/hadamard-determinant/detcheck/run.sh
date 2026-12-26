#!/bin/sh
set -eu
cd "$(dirname "$0")"
g++ -O3 -std=c++17 -Wall -Wextra count.cpp -o count
./count > distribution.csv 2> enumeration.txt
python3 verify.py > verify.txt
cat verify.txt
