# Wolfram recheck of the cubic path

Run `cubic_path.wl` (self-contained). It can be split: definitions first, then each Print. If the 30-digit part is too slow, do one time value at a time.

Expected (our own ordinary numerics):

| s | W/pi | slope/pi |
|---|---|---|
| 0 | 15.99999953 | 0.0000 |
| 0.0625 | 15.99332622 | -0.2286 |
| 0.125 | 15.97412496 | -0.3978 |
| 0.25 | 15.65996964 | -3.8728 |
| 0.3125 | 15.53027080 | -0.9502 |
| 0.375 | 15.29765296 | -7.5192 |
| 0.5 | 13.93343696 | -11.2825 |
| 0.625 | 12.60044631 | -10.6759 |
| 0.75 | 11.11015737 | -13.4515 |
| 0.875 | 9.27591256 | -15.5233 |
| 1 | 7.70727341 | -5.4605 |

Also expected: `identity A: True`; the largest step over 201 samples is negative. At s=0 the machine part is cut off at r=+-9 and reads about 15.9999995; the 30-digit part uses r=+-16 and should give 16 to about 12 digits.
Mismatch rule: a difference above 1e-5 in W/pi or 1e-2 in the slope is a real disagreement; report it as it is.
This is ordinary high-precision numerics, not a guaranteed bound.
