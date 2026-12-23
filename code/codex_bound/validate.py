from pathlib import Path
import re
def steps(t):
    # Independent generation by unique factorization, truncated to t digits.
    S={1}
    for p in (2,3,5,7):
        for x in list(S):
            y=x*p
            while y<10**t and y%10:
                S.add(y)
                y*=p
    return {s for s in S if s>=10**(t-1)}
C={t:steps(t) for t in range(1,27)}
for a,b in [(2,16),(17,17),(18,18),(19,19)]:
    k=sum(len(C[t]) for t in range(a,b+1))
    assert Path('log'+str(b)).read_text().splitlines()[-1].startswith(f'{k}/{k} ')
    if b<19:assert all(s.startswith('elapsed') for s in Path('out'+str(b)).read_text().splitlines())
assert sorted(Path('cores.txt').read_text().splitlines())==sorted(line for line in Path('out19').read_text().splitlines() if line.startswith('6 '))
for row in Path('alllog27').read_text().splitlines():
    t,count,left,_=row.split()
    assert len(C[int(t)])==int(count)
remaining=[int(line.split()[1]) for line in Path('all27').read_text().splitlines()]
assert len(set(remaining))==len(remaining)==34
assert sorted(remaining)==sorted(int(x.split()[1]) for x in Path('logrest27').read_text().splitlines())
assert not Path('rest27').read_text().startswith('6 ')
for s in remaining:assert s in C[len(str(s))]
print('15-19:',[len(C[t]) for t in range(15,20)])
print('20-26:',sum(map(len,[C[i] for i in range(20,27)])))
print('OK')
logs='repeat22 fast23 bench26 more26 next26 last26 bench28'.split()
seen=[]
for f in logs:
    lines=Path(f).read_text().splitlines()
    assert 'peak_KiB' in lines[-1]
    for row in lines:
        if 'candidates' in row:
            assert 'total 0 ' in row
            seen.append(row.split()[1])
assert sorted(seen)==sorted(Path('steps7.txt').read_text().splitlines())
print('7 terms:',len(seen),'steps verified')
