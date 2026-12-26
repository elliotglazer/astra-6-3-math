# Upper bounds on internal edges in the 7-cube by both parity counts.
E = [[0,0],[0,1]]
for i in range(2,8):
    b = 2**(i-2)
    T = [[0]*(2*b+1) for _ in range(2*b+1)]
    for a in range(b+1):
        for c in range(b+1):
            for e in range(b+1):
                for f in range(b+1):
                    T[a+e][c+f] = max(T[a+e][c+f],
                        E[a][c]+E[e][f]+min(a,f)+min(c,e))
    E = T
# The proper large set is dealt with by the complementary cut.
for t in range(1,65):
    for a in range(t+1):
        cut = 3*t+max(0,a-6)-E[a][t-a]
        assert cut >= min(t,26)
        if t>=32: assert cut>=26
        if 3<=t<32: assert 3*t-E[a][t-a]>=6
print('All cut inequalities passed.')
