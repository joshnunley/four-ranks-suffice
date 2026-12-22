"""Exact checks for equality, local expansion and whole-voter comparison."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets, product, permutations

def matrix(row):
    ranks = [row.index(i)+1 if i in row else 4 for i in range(4)]
    return [[F(int(r < s or (r == s == 4 and i != j)), r)
             for j,s in enumerate(ranks)] for i,r in enumerate(ranks)]

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

def times(M,v):
    return [dot(r,v) for r in M]

def det(M):
    if not M:
        return 1
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in M[1:]]) for i,x in enumerate(M[0]))

def combine(weights):
    return [[sum(w*A[l][i][j] for l,w in enumerate(weights)) for j in range(4)]
            for i in range(4)]

I = [(i,3,4) for i in range(3)]
Y = [(i,4,5) for i in range(3)]
Z = [(i,j,4) for i,j in permutations(range(3),2)]
labels = I + Y + Z
A = list(map(matrix,labels))
q = [F(a,7) for a in (2,2,2,1)]
b = F(2,7)

def check_rows():
    tilted = [F(13,42)]*3+[F(1,14)]
    for word in permutations(range(7),3):
        row = tuple(a if a<4 else 4+sum(i>=4 for i in word[:j]) for j,a in enumerate(word))
        M = matrix(row)
        for p,allowed in [(q,labels),(tilted,I)]:
            v = dot(q,times(M,p))
            assert v<=b and ((v==b)==(row in allowed))
    R = combine([F(1,3)]*3)
    J = [[F(x,10) for x in r] for r in
         [[-16,8,8,10],[8,-16,8,10],[8,8,-16,10],[10,10,10,-25]]]
    assert times(R,q)==[b]*4 and times(list(zip(*R)),q)==[b]*4
    assert [[dot(r,c) for c in zip(*J)] for r in R]==[[int(i==j) for j in range(4)] for i in range(4)]
    for l,M in enumerate(A):
        weights = [int(i==l) for i in range(12)]
        f,d,t = deviations(weights)
        u = [(-36*x+y-t/6) for x,y in zip(f,d)] + [t]
        v = [(54*x-y+t/6) for x,y in zip(f,d)] + [-t]
        assert u == [84*(x-b) for x in times(list(zip(*M)),q)]
        assert v == [84*(x-b) for x in times(M,q)]
    for a,c in multisets(range(12),2):
        weights = [int(a==i)+int(c==i) for i in range(12)]
        M = combine(weights)
        u = [x-2*b for x in times(list(zip(*M)),q)]
        v = [x-2*b for x in times(M,q)]
        assert dot(u,times(J,v))==cost(weights)
    print("All 210 prefix tests for both responses, inverse and 78 quadratic coefficients verified")

def center(w):
    return [x-F(sum(w),3) for x in w]

def deviations(weights):
    f,d,t = [0]*3,[0]*3,F(0)
    for (i,j,_),w in zip(labels,weights):
        f[i] += w
        if j==4:
            d[i] += 3*w
            t += 12*w
        elif j<3:
            d[i] -= 3*w
            d[j] -= 15*w
            t += 18*w
    return center(f),center(d),t

def cost(weights):
    f,d,t = deviations(weights)
    return (F(12,5)*(1944*dot(f,f)-90*dot(f,d)+dot(d,d))+F(7,2)*t*t)/84**2

def whole():
    assert F(108,245)*84**2 < (F(7,2)-F(4,90))*31**2
    assert F(108,245)*84**2/(F(12,5)*1944) < (F(4,3)-F(5*20,216))**2
    for r in (1,2):
        solutions = []
        for h in range(3):
            for specials in multisets(range(3,12),h):
                for counts in product(range(-1,3),repeat=3):
                    if sum(counts)!=r:
                        continue
                    w = list(counts)+[0]*9
                    for l in specials:
                        w[l]+=1
                        w[labels[l][0]]-=1
                    solutions.append((cost(w),w))
        z=min(val for val,w in solutions)
        best=[w for v,w in solutions if v==z]
        assert z==[None,F(108,245),F(723,1960)][r] and len(best)==3*r
        for w in best:
            if r==1:
                assert sorted(w[:3])==[0,0,1] and sum(w[3:])==0
            else:
                assert sorted(w[:3])==[0,0,1] and sum(w[3:])==sum(w[6:])==1
                i,j,_=labels[w.index(1,6)]
                assert w[i]==w[j]==0
        print("Residue",r,"minimum",z,"minimizers",len(best))
        for n in range(10,22):
            w = best[0][:]
            for i in range(3):
                w[i]+=F(n-r,3)
            R = combine(w)
            detR = det(R)
            Z = det([u+[1] for u in R]+[[-1]*4+[0]])
            deficit = (F(108,7*(35*n*n+14*n+5)) if r==1 else
                       F(3*(1205*n*n-164*n+287),56*n*(5*n-1)*(35*n*n+7*n+8)))
            assert detR==(b-deficit)*n*Z
        print("Cleared polynomial identity checked at 12 points (degree at most 8)")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_rows()
    whole()
