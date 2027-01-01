# Sharpness from two operator moment identities

`ADM.Slice.Endpoint.moment_sharp D hr hs hBJ hm hp` works for an
arbitrary continuous readout on a compact space. For continuous
real functions \(r,s,c\) with \(r,s>0\), put
\[
 A=D(r),\qquad B=D(rs),\qquad J=D(rsc),\qquad K=D(rs(4c^2+s)).
\]
The hypotheses are \([B,J]=0\) and
\[
 ABK=4AJ^2+B^3,\qquad D(r^2s)=AB .
\]
Then \(s,c,r\) all belong to `D.sharp`. That is, each preserves
products with every continuous reading. There is no global
commutativity or faithfulness assumption.

## Proof

By self-adjointness of the readings, the second identity gives
\(BA=AB=D(r^2s)\). For each vector \(v\) set
\(x=BAv,\ y=B^2v,\ z=JAv\). Then \(Ay=Bx\) and \(Bz=Jx\).
Taking the adjoint of the first identity yields \(Kx=4Jz+By\).
Consequently the two nonnegative weighted squares satisfy
\[
 \mathrm{Var}_r(s;x,y)+4\,\mathrm{Var}_{rs}(c;x,z)=0 ,
\]
where the variance is the readout of the formal square
\(g\,\|f x-y\|^2\). Each term vanishes.

For a positive weight \(g\), compactness gives \(g\ge\epsilon>0\).
A vanishing weighted square therefore forces the unweighted square to
vanish. The ordinary variance uses the minimizing center \(D(f)x\),
so it too vanishes. This is known initially only for \(x=D(r^2s)v\).
The readout defect inequality gives
\(\operatorname{Re}\langle D(r^2s)v,\mathrm{defect}(f,p)u\rangle=0\)
for every \(u,v,p\). Self-adjointness and injectivity of \(D(r^2s)\)
give \(\mathrm{defect}(f,p)=0\). This proves sharpness for \(s,c\)
without choosing an inverse. Finally
\(D(s)D(r^2)=D(r^2s)=BA=D(s)A^2\).
Cancel \(D(s)\) using injectivity, then apply the square criterion to
obtain sharpness of \(r\).

The proof isolates the operator step. Deducing the two moment identities
and the indicated commutation from geometric data is a separate step.
