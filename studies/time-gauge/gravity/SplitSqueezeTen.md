# High-density kinetic term

Import `SplitSqueezeTen`. In `ADM.Split.Squeeze`, write M = count n and
V = Moment.V > 0. The normalized degree-ten contribution in `ten_term`
is exactly

    (V / 2¹⁰) × [kineticCost n d r × (d² M)⁴]²

in squared norm. Orthogonality of separate degrees makes its square
root a lower bound for the full norm. `ten_floor_scalar` allows any
complex vacuum subtraction at every grid size. `ten_bound_all` gives
the uniform inverse constant B = 1 / √(V / 2¹⁰), and `ten_bound`
specializes to the sequence W.index j without subtraction.

`top_wick h z F` shows that the highest component of a homogeneous
length-K Wick block is the original operator for any background z and
operator family F. `top_component` also allows shorter words and
`above_wick` gives zero strictly above the degree cap. In the normal
the potential ends at degree eight. Each surviving kinetic word has
length ten. Rescaling the Fock frame to unit covariance identifies its
vacuum products with the unit-site model on every grid. This gives
`kinetic_exact_gram`, with covariance (M / 2)¹⁰ V on the diagonal
and zero at distinct sites.
