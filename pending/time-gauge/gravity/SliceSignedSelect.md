# A plane with a supported maximizing direction

Import `SliceSignedSelect`, namespace `ADM.Slice.Signed`. The input to `select m c M hs hp` is a positive normalized scalar mean on a compact topological space, a continuous linear map c and a continuous bilinear map M from the real plane into continuous real functions. Symmetry and strict positive definiteness are required pointwise on the entire compact parameter space.

The result is `∃ v w L K, Selection m c M v w L K`. Write s = M(v,v), g = M(v,w), u = M(w,w) and a,b = c(v) + L ± √s.

- The directions v,w are independent, K is positive, 0 < b < a and su − g² > 0 everywhere.
- On the support of m, a ≤ 1 with equality attained. There, (c(w) + g/√s)² ≤ K(1 − a). Thus the transverse derivative is zero at **every** supported maximizer, as `Selection.at_top` records.

The proof maximizes c(v) + √M(v,v) on the product of the support and the Euclidean unit circle. Let R be this maximum and w a quarter-turn of a maximizing v. Testing v and −v gives R > 0. For any supported parameter the linear form with coefficients A = c(v) + √s and D = c(w) + g/√s is bounded above by R on the unit circle. This follows from the positive Gram determinant, proved by evaluating M on s w − g v. Testing the normalized coefficient vector gives A² + D² ≤ R², hence D² ≤ 2R(R − A).

Take B = 1 + ‖√s − c(v)‖∞, τ = 1/(R+B). Replacing v by τv and setting L = τB makes the lower root positive everywhere. It leaves D unchanged and multiplies R − A by τ. The proof uses K = 2R(R+B).

The global positivity and the support-restricted upper bound have distinct roles. No upper bound by 1 outside the support, uniqueness of a maximizing parameter, or differentiability in the label is assumed or inferred.
