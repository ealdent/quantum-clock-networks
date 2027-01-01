# Two isolated outcomes in a weighted matrix identity

Import `SliceLaunchPair` and open `ADM.Slice.LaunchPair`. The effects here
can be arbitrary bounded operators on a complex normed space with
\(\sum_iP_i=I\). For \(a\ne b\), `Isolated P a b` means that products of
either selected operator with each outside operator vanish in both orders.

The row and column sums imply
\[
  P_a-P_a^2=P_aP_b=P_bP_a=P_b-P_b^2.
\]
In particular the two operators commute. Left multiplication by \(P_a+P_b\)
retains precisely the two selected outer rows. `isolate` therefore turns
\[
 \sum_{i,j}z_{ij}P_iP_jv=\sum_i z_{ii}P_i v
 \quad\text{into}\quad
 (z_{aa}-z_{ab}-z_{ba}+z_{bb})(P_a-P_a^2)v=0 .
\]
The first index is the outer operator. The complex matrix need not be
symmetric. `cross_zero` yields \(P_aP_bv=0\) for a nonzero mixed difference.
An identity on a single vector gives this conclusion on that vector.
An operator conclusion requires enough such vectors.
