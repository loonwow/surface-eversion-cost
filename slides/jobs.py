import sys
L, which = int(sys.argv[1]), sys.argv[2]
J=[]
if which=='main':
    for s in range(1,31):
        for k in ['below-low','below-mid','below-high','below-bump']:
            for a in (0.03,0.1): J.append(f'{k}:{s}:{a}')
        for k in ['low','mid','high','vec','bump']:
            for a in (0.02,0.08): J.append(f'{k}:{s}:{a}')
    for s in range(1,11):
        J += [f'big:{s}:0.15', f'sym:{s}:0.03']
elif which=='fine':
    for s in range(1,7):
        for k in ['below-low','below-mid','below-high','below-bump']:
            J.append(f'{k}:{s}:{[0.03,0.1][s%2]}')
        for k in ['low','mid','high','vec','bump']: J.append(f'{k}:{s}:{[0.02,0.08][s%2]}')
elif which=='finest':
    for s in (1,2):
        for k in ['below-low','below-mid','below-bump','low','mid','vec','bump']:
            J.append(f'{k}:{s}:{0.1 if k.startswith("below") else 0.05}')
elif which=='gd':
    for s in (1,2,3,4):
        J += [f'below-mid:{s}:0.1', f'below-bump:{s}:0.1', f'mid:{s}:0.02', f'bump:{s}:0.02']
print('\n'.join(J))
