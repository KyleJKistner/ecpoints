"""Verify the two-place linear algebra of Twist_Quartets, Section 3."""
from itertools import combinations
spaces={frozenset({0})}
for _ in range(4):
    spaces.update({frozenset(set(U)|{x^v for x in U})
                       for U in spaces for v in range(1,16)})
assert len(spaces)==67
def d(U):
    return len(U).bit_length()-1
P=frozenset(range(4))
Q=frozenset(range(0,16,4))
count=0
for U in spaces:
    cost=len(U&P)+len(U&Q)-2
    if d(U)>=3:
        assert cost>=2
    if d(U)==2:
        if U==P or U==Q:
            assert cost==3
        else:
            for A in combinations([1,2,3],2):
                for B in combinations([4,8,12],2):
                    assert any(U.isdisjoint([a,b,a^b]) for a in A for b in B)
                    count+=1
print(len(spaces),"subspaces checked")
print(count,"non-coordinate plane and line choices checked")

