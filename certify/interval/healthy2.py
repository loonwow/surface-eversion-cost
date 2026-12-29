import re
s=open('healthy.py').read().replace('range(8)','[0]').replace('/32','/64').replace('first sixteenth','first thirty-second')
exec(s)
