# Which class is our path in? (29 Dec 2026, floating point, NOT proved)
By an Opus helper; not independently rerun or reviewed. Script: deg.py (run: python3 deg.py 20 128 192 4).
- Invariant d in Z+1/2 (helper's derivation from Smale-Hirsch): degree of the SO(3) frame map over the path. Mirroring negates d; W unchanged.
- Froissart-Morin has d = +-1/2: Max-Banchoff as quoted by Hughes (original not opened), plus the helper's reading.
- Computed: d = -0.4955 (degree 16, 64x96), -0.49906 (degree 20, 128x192). So the path appears to be Froissart-Morin or its mirror.
- Time-reversal symmetry alone does not fix d.
To make rigorous: prove the d lemma; enclose the integral (error < 1/2) or count preimages; tail below 8pi is embedded (Li-Yau + Hatcher, from memory); confirm Riviere's chirality convention.
