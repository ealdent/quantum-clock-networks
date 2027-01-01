# A two-direction Saint-Venant identity for signed normal readings

Import `SliceSignedCurl`, namespace `ADM.Slice.Signed`. For a real normed space W, an open U ⊆ W, compact Ω and a continuous real-linear m on C(Ω,ℝ), set F = m ∘ d and write H(f) for the Fréchet Hessian. Assume throughout U that

    F H(F)[v,w] = m(d H(d)[v,w])    for every v,w.

Then `determinant m hu hd hl hx v w` gives

    H(F)[v,v] H(F)[w,w] − H(F)[v,w]²
      = m(H(d)[v,v] H(d)[w,w] − H(d)[v,w]²).

The stated theorem takes C⁴ data. `saint_venant` gives the same conclusion for C³. Neither theorem requires m to be positive or normalized, nor d to have a fixed sign. `hessian_comp` passes the derivative through m. With the equivalent hypothesis written using m(H(d)), `covariance` gives Cov(Hvv,Hww) = Var(Hvw) for a probability mean.

The proof differentiates the row identity on a neighborhood. First, `curl_mul` uses the product rule and mixed derivative symmetry. For R(v,u) = f H(f)[v,u], `curl_first` computes

    Dv R(w,u) − Dw R(v,u) = (Dv f) H(f)[u,w] − (Dw f) H(f)[u,v].

The right side uses only second derivatives. Taking its skew derivative in u along a,b gives twice the corresponding mixed Hessian minor by `curl_second`. The third derivatives cancel, so no fourth derivative is needed. `minor_read` transports every such minor through a continuous linear map between real normed commutative algebras. It suffices to have C³ germs and the product identity nearby, even for independent functions f and F. An equality at one point would not justify this argument.

The result is a necessary compatibility condition. It does not assert that the constraint algebra supplies the row identity on an open patch, or that this determinant condition by itself rules out mixed orientations.
