# Moving states and symmetric extensions

Import `SplitRecovery`, namespace `ADM.SplitWick.Recovery`. This is a conditional theorem about the full ambient Hilbert space. The two moment estimates below must be established for a given regulator.

Let Hⱼ be symmetric polynomial operators, sⱼ a real scale tending to positive infinity, and Aⱼ = Hⱼ/sⱼ. The condition `Moments A V` requires V > 0, symmetry and the following statements for fixed polynomial tests.

1. For every u,w, ⟨u,Aⱼ²w⟩ → V⟨u,w⟩.
2. For each u, ‖Aⱼ²u‖² is eventually bounded by a constant depending on u.

The second estimate is a fourth moment of the original action after rescaling. No bound uniform over tests is used. The first moments vanish automatically if Hⱼ converges between fixed polynomial tests to any finite form (`centered_rescale`).

The embedding J preserves the polynomial Gram product and has dense range. Inputs xⱼ may have infinite support. For normalized outputs yⱼ, the only required graph condition is

    ⟨Ju,yⱼ⟩ = ⟨J(Aⱼu),xⱼ⟩    for every test u and cutoff j.

Any symmetric extension of the prescribed action satisfies this on its domain, even if the extensions change at every cutoff. The proofs work in an inner product space without assuming completeness of the ambient space.

## Sharp lower bound

If xⱼ → v in norm, `Graph.lower` gives

    liminf ‖yⱼ‖ ≥ √V ‖v‖.

The Lean statement asserts the eventual inequality for every strict lower bound. Testing against J(Aⱼu) transfers the second moment to the moving inputs. The fourth moment bound controls the error of replacing v by a dense test. A single test close to v then suffices for any prescribed strict lower bound.

With vanishing first moments, `Graph.uniform` strengthens this to

    liminf inf_{z ∈ ℂ} ‖yⱼ − bⱼ − z xⱼ‖ ≥ √V ‖v‖

for every norm-convergent correction bⱼ. The estimate holds simultaneously for all complex z at each sufficiently large cutoff. To eliminate z, set p = ⟨Ju,xⱼ⟩ and q = ⟨J(Aⱼu),xⱼ⟩. The linear test p⟨J(Aⱼu),·⟩ − q⟨Ju,·⟩ kills xⱼ exactly. The first moment condition gives q → 0 and removes the converging correction. Thus even unbounded scalar adjustments are allowed.

`Moments.sharp` produces polynomial inputs converging to any v, with output norms tending to √V ‖v‖. With vanishing first moments these outputs tend weakly to zero, as does every bounded sequence of normalized outputs (`Graph.weak_zero`). For v ≠ 0 their norms prevent strong convergence.

## Original units

Use `Graph J H x y` for unscaled outputs. `Graph.ratio` gives the same lower bound for ‖yⱼ‖/sⱼ. In particular a nonzero norm limit of the inputs forces ‖yⱼ‖ → ∞. With polynomial matrix convergence, `Graph.obstruction` gives ‖yⱼ − zⱼ xⱼ‖ → ∞ for any complex scalar sequence. `Graph.bounded_correction` includes an arbitrary additional bounded output correction. More generally `Graph.shifted_ratio` allows corrections converging in norm after division by sⱼ.

For the equation (Hⱼ − zⱼ)xⱼ = bⱼ with bounded right sides, `forced_zero` implies that any strong solution limit must vanish. At the normalized scale, fixed z and fixed forcing b, `normalized_forced_zero` forces b itself to vanish if solutions converge strongly. These assertions concern solutions when they exist. They do not construct extensions, guarantee invertibility or exclude weak convergence.
