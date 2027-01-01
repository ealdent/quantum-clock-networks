# Symmetry with a half-weight lapse and total volume

Fix a smooth real lapse \(N\), arbitrary scalar interaction and cosmological term. On the polynomial domain set
\[
 A=H_{v^{-1/2}}[N],\quad V=M_{I[v]},\quad C=[A,V],
 \quad Y=[C,V],\quad k=\tfrac9{32}I[N^2].
\]
Here \(v=\sqrt{\det q}\), \(I\) is normalized torus average and \(M\) is multiplication. The constant wave is denoted by \(1\).

## Exact operator relation

[HalfSymContact.lean](HalfSymContact.lean) proves
\[
 C1=0,\qquad Y=\tfrac34 M_{I[N\sqrt v]},\qquad [C,Y]=k\,\mathrm{Id}.
\]
In particular \(C^2(V1)=k\,1\). The nested commutator acts on every polynomial wave. The stronger `nested_smeared` allows independent profiles in both normal actions and all three volume factors. With \(C_{N,f}=[H_{v^{-1/2}}[N],M_{I[fv]}]\), it gives
\[
 [C_{N,f},[C_{M,g},M_{I[hv]}]]=\tfrac9{32}I[NMfgh]\,\mathrm{Id}.
\]
The potential commutes with all multipliers. The kinetic double commutators in [HalfLapseOperators.lean](HalfLapseOperators.lean) and the two volume contacts in [HalfLapseContact.lean](HalfLapseContact.lean) supply the calculation. In the total-volume identity \(k>0\) for every nonzero \(N\), including sign-changing profiles.

## A finite test for any pairing

Take any complex submodule \(W\) preserved by \(A,V\). The result requires no algebra closure of \(W\). Allow \(B(x,y)\) complex linear in its second argument with no assumptions on the first. Define
\[
 d_T(x,y)=B(x,Ty)-B(Tx,y).
\]
For \(Cx=Cy=0\), set \(z=Yy\). The four-term identity `Pair.balance` in [HalfSymPair.lean](HalfSymPair.lean) is
\[
 k B(x,y)=d_A(x,Vz)-d_V(x,Az)+d_V(Ax,z)-d_A(Vx,z).
\]
If both operators are symmetric, \(B\) vanishes on \(\ker C\times\ker C\) for \(N\ne0\) by `C_null`. Thus `seed_null` gives \(B(1,1)=0\) whenever \(1\in W\). There is no positivity, measure, eigenfunctional or spatial-constraint hypothesis. For an indefinite pairing this conclusion alone does not put the seed in the radical. `Pair.four_test` shows that for \(y=x\) and \(B(x,x)=1\) at least one of these four defects has modulus at least \(k/4\). No other matrix elements are required.

## Inner products and cutoffs

[HalfSymBound.lean](HalfSymBound.lean) allows a linear image \(J:W\to K\) in a complex inner product space. Suppose \(A,V\) are symmetric for the pullback inner product. Then \(C\) is skew and \(Y\) symmetric there. For arbitrary real \(a,b\), `Pair.uncertainty` gives
\[
 k\|Jx\|^2\le 2\|J(Cx)-iaJx\|\,\|J(Yx)-bJx\|.
\]
`Pair.eigen_null` even allows \(J(Cx)=sJx\) with arbitrary complex \(s\). This forces \(Jx=0\) for \(k\ne0\). `seed_image_zero` specializes to the seed. No boundedness or self-adjoint extension is used.

[HalfSymFinite.lean](HalfSymFinite.lean) proves an independent finite-matrix test. On every nonzero finite-dimensional space the normalized trace of \([C,Y]-k\,\mathrm{Id}\) is exactly \(-k\), for arbitrary matrices \(A,V\) defining the commutators. Hence `no_finite_quotient` rules out a nonzero finite-dimensional quotient that intertwines both actions exactly. This trace test allows approximations on selected vectors with errors elsewhere.

These obstructions require total-volume multiplication as an operator on the chosen domain. They leave open domains carrying integrated half-densities without that multiplier. They concern a symmetric realization of the specified operators, a separate question from positivity of a dual solution on a test algebra.
