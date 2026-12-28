#!/bin/bash
# many.sh FROM BATCHES : batches of 200
for ((i=0;i<$2;i++)); do python3 fuzz.py $(($1+i*200)) 200 7 2>&1 | cut -c1-700; done
