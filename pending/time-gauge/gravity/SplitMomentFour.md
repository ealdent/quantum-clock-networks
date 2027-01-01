# A uniform fourth moment on the polynomial core

Import `SplitMomentFour`. The main results are `ADM.Split.Moment.fourth_uniform` and its eventual version `fourth`.

For fixed polynomial vectors \(u,v\) and any fixed smooth real lapse \(f\), Lean proves

\[
     \left|\langle u,A_{f,j}^4 v\rangle\right|\le D(u,v,f)
     \qquad\text{for every }j.
\]

Here \(S=\mathrm{count}(W.\mathrm{index}\ j)\) is the number of sites, and \(A_{f,j}=S^{-1/2}\sum_x f(x)\,\mathrm{cell}_j(x)\) uses the normalized ADM cells. The four factors are multiplied in order on the same finite grid.

The proof starts from `fourth_cells`. Let \(C\) bound all ordered four-cell matrix elements, with the improved bound \(C/S^2\) when any one center lies outside the radius-four neighborhoods of the other three. Let \(M\) bound the absolute value of the sampled lapse.

* Isolated configurations contribute at most \(M^4 C S^2\) before the outer normalization, by counting at most \(S^4\) tuples.
* If no center is isolated, the first center has a neighbor in one of three positions, with at most \(9^3\) candidate sites for that neighbor. The remaining two centers are adjacent or can be joined through the first pair by at most three edges. They therefore lie within twelve periodic steps of each other in every coordinate. There are at most \(25^3\) choices for the last site once its partner is fixed. This gives an upper bound of \(3\cdot9^3\cdot25^3 S^2\) ordered tuples, including repeated sites. The three cases may overlap.
* The four normalizing factors give exactly \(S^{-2}\). Thus \(D=(3\cdot9^3\cdot25^3+1)M^4 C\) suffices.

This bound is uniform in the cutoff for each fixed pair of test vectors. It gives no bound independent of the vectors and makes no claim of convergence of fourth moments.
