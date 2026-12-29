import os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
# data.json holds the recorded runs (certify/out may be overwritten by later runs). Add new runs there; page.html draws them.
open("index.html","w").write(open("page.html").read().replace("__DATA__",open("data.json").read()))
