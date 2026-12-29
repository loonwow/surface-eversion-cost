cd /tmp/slides; export OMP_NUM_THREADS=1
python3 jobs.py 28 main | xargs -n10 -P4 python3 slide.py 28 > log28.txt 2>> err.txt
PURE=1 sh -c 'python3 jobs.py 20 fine | xargs -n4 -P4 python3 slide.py 20' > logp.txt 2>> err.txt
python3 jobs.py 36 fine | xargs -n4 -P4 python3 slide.py 36 > log36.txt 2>> err.txt
PURE=1 sh -c 'python3 jobs.py 28 finest | xargs -n2 -P4 python3 slide.py 28' >> logp.txt 2>> err.txt
python3 jobs.py 48 finest | xargs -n2 -P4 python3 slide.py 48 > log48.txt 2>> err.txt
STOP=4.001 sh -c 'python3 jobs.py 20 finest | xargs -n2 -P4 python3 slide.py 20' > logr.txt 2>> err.txt
echo ALLDONE >> err.txt
