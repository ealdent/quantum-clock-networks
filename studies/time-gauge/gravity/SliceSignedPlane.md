# Signed characteristic planes and the determinant law

Import `SliceSignedPlane`, namespace `ADM.Slice.Signed.Plane`. The structure in `SliceSignedPlaneBase` contains continuous nonzero signed r, a continuous linear c, and a continuous symmetric positive definite bilinear M on the parameter plane, all valued in the real continuous functions on compact Ω. With pointwise products,

    Q(x) = (1 − c(x))² − M(x,x)
    d(x) = r √Q(x)
    B(x,v) = (1 − c(x)) c(v) + M(x,v)
    H(x,v,w) = r² ( M(v,w) − c(v)c(w) + B(x,v) B(x,w)/Q(x) ).

The pointwise formula for H is used near x = 0. Here Q is uniformly positive by compactness and d never vanishes. The mean of d can vanish.

## Actual derivatives

`d_contDiffAt` and `d_smooth` prove C³ regularity in the uniform norm. The inverse function theorem for y ↦ y²/2 at the constant function 1 identifies the continuous positive root locally with a smooth inverse. Multiplication by r then permits either orientation without changing the branch of the square root.

Differentiating d² = r²Q gives d Dᵥd = −r²B(x,v). Differentiating once more and using symmetry of M gives `second_d` and `second_div`

    d D²ᵥw d = −H(x,v,w),     −D²ᵥw d = H(x,v,w)/d.

Thus H and H/d are represented locally by continuous functions of the label. This also makes the universally quantified test functions in `Law` available. The proof uses no derivatives in Ω.

## Transfer

For a scalar mean m, `p.Law m` assumes m(d) m(H/d) = m(H) for every pair of directions throughout a neighborhood of zero. The theorem `p.hessian_law m hl` derives the hypotheses of `SliceSignedCurl` using actual Fréchet derivatives. For X = H(v,v), Y = H(v,w), Z = H(w,w), J = (XZ − Y²)/d², the result `p.det_law m hl` states, simultaneously for all v,w near the launch in x,

    m(d)² m(J) = m(X) m(Z) − m(Y)².

No division by m(d), equality of signs of r, or finite support is used. The derivation starts with the scalar law on a neighborhood. It does not infer the law from data at one tilt or establish a sign selection by itself.
