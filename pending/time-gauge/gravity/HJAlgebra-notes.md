# Off-shell brackets for the gradient expansion

For any real $c$ and complex scalar $x$, write $K_N$ for the ADM mixed-Hessian kinetic operator, $V$ for multiplication by total volume and $U_N$ for multiplication by the integrated potential with zero scalar interaction and zero cosmological constant. The latter includes both curvature and scalar gradients. Define

$$
T_N=K_N+ic[K_N,V],\qquad A_N(x)=T_N+xU_N .
$$

On the whole polynomial wave space, `deformed_algebra` proves

$$
[D_X,D_Y]=iD_{[X,Y]},\qquad [D_X,A_N(x)]=iA_{X(N)}(x),\qquad
[A_N(x),A_M(x)]=ixS(N,M).
$$

Here $S$ uses the inverse metric of each configuration. With lapses $1,\sin x^0$ and a volume wave smeared against the same sine, `deformed_witness` detects a nonzero bracket for every $x\ne0$. The tilt alone commutes. At $x=1$, the original ADM normal after the finite volume-phase commutator shift is recovered when $3c^2/8=2\Lambda$, by `tilted_eq`.

The pure kinetic identity follows from the highest-order ADM cancellation with both potentials omitted. Commuting this identity twice with $V$ and using $[[K_N,V],V]=3V_N/4$, where $V_N$ multiplies by the lapse-smeared volume, reduces the quadratic tilt to a kinetic–volume cross term. Comparing the ADM brackets at $\Lambda=0$ and $1/2$ kills that term. Spatial invariance of total volume and the polarized ADM identity remove the drift–gradient cross term.

`normal_recursion_shift` shows that the normal coefficient equations alone force $S(N,M)p_n=0$ at every order. It uses adjacent equations and the commutation of the potential multipliers. In particular, `S_amplitude` applies to the formal solution for $c\ne0$. No series has been evaluated at a numerical parameter. These statements use the given polynomial domain and kinetic prescription. They give neither convergence nor a physical inner product.
