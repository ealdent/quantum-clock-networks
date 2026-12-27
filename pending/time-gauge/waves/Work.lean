import Holds

/- How much a solution can grow when only the work of the disturbance is known. -/
namespace Work
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Stays

section states
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **A state cannot grow by more than the work done on it.** The state x obeys
    x' = ω y, y' = -ω (x + z + r). What counts is not the size of the disturbance
    r but the work -2 ω ⟨y, r⟩ that it does. A disturbance that is large and only
    takes energy away is allowed. -/
theorem works {x y z r : ℝ → F} {N ω κ μ ℓ L R : ℝ → ℝ} {N' : ℝ → ℝ} {a t : ℝ} (at' : a ≤ t)
    (hx : ∀ s ∈ Set.Icc a t, HasDerivAt x ((ω s : ℂ) • y s) s)
    (hy : ∀ s ∈ Set.Icc a t, HasDerivAt y (-((ω s : ℂ) • (x s + z s + r s))) s)
    (hN : ∀ s ∈ Set.Icc a t, HasDerivAt N (N' s) s) (fall : ∀ s ∈ Set.Icc a t, N' s ≤ 2 * ω s * (inner ℂ (y s) (z s)).re + ℓ s * ‖x s‖ ^ 2)
    (low : ∀ s ∈ Set.Icc a t, -(1 / 2) * ‖x s‖ ^ 2 ≤ N s) 
    (hr : ∀ s ∈ Set.Icc a t, -(2 * ω s * (inner ℂ (y s) (r s)).re) ≤ 2 * κ s * total x y N s + 2 * μ s * Real.sqrt (total x y N s))
    (e1 : ∀ s ∈ Set.Icc a t, 0 ≤ κ s) (e2 : ∀ s ∈ Set.Icc a t, 0 ≤ μ s) (l0 : ∀ s ∈ Set.Icc a t, 0 ≤ ℓ s)
    (hL : ∀ s ∈ Set.Icc a t, HasDerivAt L (κ s + ℓ s) s) (hR : ∀ s ∈ Set.Icc a t, HasDerivAt R (μ s) s) :
    Real.sqrt (total x y N t) ≤ Real.exp (L t - L a) * (Real.sqrt (total x y N a) + (R t - R a)) := by
  have ne : (Set.Icc a t).Nonempty := ⟨a, le_rfl, at'⟩
  -- the total bounds both sizes
  have T1 : ∀ s ∈ Set.Icc a t, ‖y s‖ ^ 2 + 1 / 2 * ‖x s‖ ^ 2 ≤ total x y N s := fun s h => by have := low s h; simp only [total]; linarith
  have T0 : ∀ s ∈ Set.Icc a t, 0 ≤ total x y N s := fun s h => le_trans (by positivity) (T1 s h)
  let T' : ℝ → ℝ := fun s => 2 * (inner ℂ (y s) (-((ω s : ℂ) • (x s + z s + r s)))).re + 2 * (inner ℂ (x s) ((ω s : ℂ) • y s)).re + N' s
  have dT : ∀ s ∈ Set.Icc a t, HasDerivAt (total x y N) (T' s) s := fun s h => by
    have n : ∀ {u : ℝ → F} {u' : F}, HasDerivAt u u' s → HasDerivAt (fun s => ‖u s‖ ^ 2) (2 * (inner ℂ (u s) u').re) s := fun {u u'} hu => by
      have h1 := hu.inner ℂ hu
      have h2 := reCLM.hasFDerivAt.comp_hasDerivAt s h1
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp only [Function.comp, reCLM_apply]
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (u s)).symm
      · rw [reCLM_apply, add_re, ← inner_conj_symm u' (u s), conj_re]; ring
    exact ((n (hy s h)).add (n (hx s h))).add (hN s h)
  -- how fast the total can grow
  have rate : ∀ s ∈ Set.Icc a t, T' s ≤ 2 * (κ s + ℓ s) * total x y N s + 2 * μ s * Real.sqrt (total x y N s) := fun s h => by
    have q1 := T1 s h
    have c1 : (inner ℂ (x s) ((ω s : ℂ) • y s)).re = ω s * (inner ℂ (y s) (x s)).re := by
      rw [inner_smul_right, re_ofReal_mul, ← inner_conj_symm (y s) (x s), conj_re]
    have c2 : (inner ℂ (y s) (-((ω s : ℂ) • (x s + z s + r s)))).re = -(ω s * ((inner ℂ (y s) (x s)).re + (inner ℂ (y s) (z s)).re + (inner ℂ (y s) (r s)).re)) := by
      rw [inner_neg_right, inner_smul_right, neg_re, re_ofReal_mul, inner_add_right, inner_add_right, add_re, add_re]
    have c4 : ℓ s * ‖x s‖ ^ 2 ≤ ℓ s * (2 * total x y N s) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖y s‖]) (l0 s h)
    have f := fall s h
    have g := hr s h
    simp only [T']
    rw [c1, c2]
    linarith
  -- the same for the root, first with a little more room
  have room : ∀ η : ℝ, 0 < η → Real.sqrt (total x y N t) ≤ Real.exp (L t - L a) * (Real.sqrt (total x y N a + η ^ 2) + (R t - R a)) := fun η η0 => by
    let g : ℝ → ℝ := fun s => Real.sqrt (total x y N s + η ^ 2)
    have g0 : ∀ s ∈ Set.Icc a t, 0 < g s := fun s h => Real.sqrt_pos.mpr (by have := T0 s h; positivity)
    have dg : ∀ s ∈ Set.Icc a t, HasDerivAt g (T' s / (2 * g s)) s := fun s h =>
      ((dT s h).add_const (η ^ 2)).sqrt (by have := T0 s h; positivity)
    have gr : ∀ s ∈ Set.Icc a t, T' s / (2 * g s) ≤ (κ s + ℓ s) * g s + μ s := fun s h => by
      have := g0 s h
      have gg : g s * g s = total x y N s + η ^ 2 := Real.mul_self_sqrt (by have := T0 s h; positivity)
      have le : Real.sqrt (total x y N s) ≤ g s := Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      have k1 : 0 ≤ κ s + ℓ s := by have := e1 s h; have := l0 s h; positivity
      have k2 : 0 ≤ μ s := e2 s h
      rw [div_le_iff₀ (by positivity)]
      refine (rate s h).trans ?_
      have m1 := mul_le_mul_of_nonneg_left (show total x y N s ≤ g s * g s by rw [gg]; linarith [sq_nonneg η]) k1
      have m2 := mul_le_mul_of_nonneg_left le k2
      linarith
    have mL : ∀ s ∈ Set.Icc a t, L a ≤ L s := fun s h => by
      have := monotoneOn_of_deriv_nonneg (convex_Icc a t) (fun s h => (hL s h).continuousAt.continuousWithinAt) (fun s h => (hL s (interior_subset h)).differentiableAt.differentiableWithinAt)
        (fun s h => by
          have h' := interior_subset h
          rw [(hL s h').deriv]
          have := e1 s h'; have := l0 s h'; positivity)
      exact this ⟨le_rfl, at'⟩ h h.1
    have anti : AntitoneOn (fun s => Real.exp (-(L s - L a)) * g s - (R s - R a)) (Set.Icc a t) := by
      have d : ∀ s ∈ Set.Icc a t, HasDerivAt (fun s => Real.exp (-(L s - L a)) * g s - (R s - R a))
          (Real.exp (-(L s - L a)) * -(κ s + ℓ s) * g s + Real.exp (-(L s - L a)) * (T' s / (2 * g s)) - μ s) s := fun s h =>
        ((((hL s h).sub_const (L a)).neg.exp).mul (dg s h)).sub ((hR s h).sub_const (R a))
      refine antitoneOn_of_deriv_nonpos (convex_Icc a t) (fun s h => (d s h).continuousAt.continuousWithinAt) (fun s h => (d s (interior_subset h)).differentiableAt.differentiableWithinAt) fun s h => ?_
      have h' := interior_subset h
      rw [(d s h').deriv]
      have x0 := Real.exp_pos (-(L s - L a))
      have x1 : Real.exp (-(L s - L a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mL s h'])
      have k2 : 0 ≤ μ s := e2 s h'
      have m1 := mul_le_mul_of_nonneg_left (gr s h') x0.le
      have m2 := mul_le_mul_of_nonneg_right x1 k2
      linarith
    have := anti ⟨le_rfl, at'⟩ ⟨at', le_rfl⟩ at'
    simp only [sub_self, neg_zero, Real.exp_zero, one_mul, sub_zero] at this
    have mul := mul_le_mul_of_nonneg_left (show Real.exp (-(L t - L a)) * g t ≤ g a + (R t - R a) by linarith) (Real.exp_pos (L t - L a)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at mul
    exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg η])).trans mul
  have lim : Tendsto (fun η : ℝ => Real.exp (L t - L a) * (Real.sqrt (total x y N a + η ^ 2) + (R t - R a))) (𝓝[>] 0) (𝓝 (Real.exp (L t - L a) * (Real.sqrt (total x y N a) + (R t - R a)))) := by
    have : Continuous fun η : ℝ => Real.exp (L t - L a) * (Real.sqrt (total x y N a + η ^ 2) + (R t - R a)) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall room)

end states

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V}

/-- **The same for the constraint.** The disturbance may do the work A s^(-m) per
    size, relative to the solution, and the work μ besides. -/
theorem bound {f v ρ : ℝ → Shape n → V} (a : w.Runs f v ρ) {A m S t : ℝ} {μ R : ℝ → ℝ} (m1 : 1 < m) (A0 : 0 ≤ A) (S1 : 1 ≤ S) (d : ∀ s, S ≤ s → Holds.dip w s ≤ 1 / 2) (St : S ≤ t)
    (hr : ∀ s ∈ Set.Icc S t, -(2 * w.pace s * (inner ℂ (pack (v s)) (pack (ρ s))).re) ≤ 2 * (A * s ^ (-m)) * Holds.size w f v s + 2 * μ s * Real.sqrt (Holds.size w f v s))
    (μ0 : ∀ s ∈ Set.Icc S t, 0 ≤ μ s) (hR : ∀ s ∈ Set.Icc S t, HasDerivAt R (μ s) s) :
    Real.sqrt (Holds.size w f v t) ≤ Real.exp (A / (m - 1) + 1 / 2) * (Real.sqrt (Holds.size w f v S) + (R t - R S)) := by
  have m0 : 0 < m - 1 := by linarith
  have q1 := w.q1
  have rq := Holds.rq (w := w)
  have pos : ∀ s ∈ Set.Icc S t, 0 < s := fun s h => by linarith [h.1]
  choose! N' dN hN using fun s (h : 0 < s) => Holds.load_moves a h
  let ℓ : ℝ → ℝ := fun s => w.low * ((2 * w.q - w.r) * w.b₂ s / s) + ‖w.H‖ * (2 * w.q * w.b₃ s / s)
  let L : ℝ → ℝ := fun s => A / (1 - m) * s ^ (1 - m) - Holds.dip w s
  have pr : ∀ (C s : ℝ), 0 < s → HasDerivAt (fun s => C / (1 - m) * s ^ (1 - m)) (C * s ^ (-m)) s := fun C s h => by
    refine ((power (1 - m) h).const_mul (C / (1 - m))).congr_deriv ?_
    have : 1 - m ≠ 0 := by linarith
    rw [show 1 - m - 1 = -m by ring]; field_simp
  have key := works (x := fun s => pack (f s)) (y := fun s => pack (v s)) (z := fun s => pack (w.push f s)) (r := fun s => pack (ρ s)) (N := Holds.load w f) (N' := N') (ω := w.pace)
    (κ := fun s => A * s ^ (-m)) (μ := μ) (ℓ := ℓ) (L := L) (R := R) St
    (fun s h => a.moves₁ (pos s h)) (fun s h => a.moves₂ (pos s h)) (fun s h => dN s (pos s h)) (fun s h => hN s (pos s h))
    (fun s h => by
      have l := Holds.load_low a (pos s h)
      have := mul_le_mul_of_nonneg_right (d s h.1) (sq_nonneg ‖pack (f s)‖)
      simp only; linarith)
    hr (fun s h => mul_nonneg A0 (Real.rpow_nonneg (pos s h).le _)) μ0
    (fun s h => by
      obtain ⟨-, p2, p3⟩ := Holds.b_pos (w := w) (pos s h)
      have := w.low0
      have s0 := pos s h
      exact add_nonneg (mul_nonneg w.low0 (div_nonneg (mul_nonneg (by linarith) p2) s0.le)) (mul_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg (by linarith) p3) s0.le)))
    (fun s h => by
      have s0 := pos s h
      have d2 : HasDerivAt w.b₂ ((w.r - 2 * w.q) * w.b₂ s / s) s := Holds.fall s0
      have d3 : HasDerivAt w.b₃ (-2 * w.q * w.b₃ s / s) s := Holds.fall s0
      refine ((pr A s s0).sub ((d2.const_mul w.low).add (d3.const_mul ‖w.H‖))).congr_deriv ?_
      simp only [ℓ]; ring)
    hR
  have P : ∀ s : ℝ, 0 < s → 0 < s ^ (1 - m) := fun s h => Real.rpow_pos_of_pos h _
  have t0 : 0 < t := by linarith
  have S0 : 0 < S := by linarith
  have small : S ^ (1 - m) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos S1 (by linarith)
  have neg : ∀ C : ℝ, C / (1 - m) = -(C / (m - 1)) := fun C => by rw [show 1 - m = -(m - 1) by ring, div_neg]
  have dip0 : 0 ≤ Holds.dip w t := by
    obtain ⟨-, p2, p3⟩ := Holds.b_pos (w := w) t0
    exact add_nonneg (mul_nonneg w.low0 p2) (mul_nonneg (norm_nonneg _) p3)
  have Lt : L t - L S ≤ A / (m - 1) + 1 / 2 := by
    have c0 : 0 ≤ A / (m - 1) := by positivity
    have := d S le_rfl
    have := mul_le_mul_of_nonneg_left small c0
    have := mul_nonneg c0 (P t t0).le
    simp only [L]
    rw [neg]
    linarith
  have mono : R S ≤ R t := by
    have := monotoneOn_of_deriv_nonneg (convex_Icc S t) (fun s h => (hR s h).continuousAt.continuousWithinAt) (fun s h => (hR s (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun s h => by rw [(hR s (interior_subset h)).deriv]; exact μ0 s (interior_subset h))
    exact this ⟨le_rfl, St⟩ ⟨St, le_rfl⟩ St
  exact key.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr Lt) (by
    have := Real.sqrt_nonneg (Stays.total (fun s => pack (f s)) (fun s => pack (v s)) (Holds.load w f) S)
    linarith))

#print axioms works
#print axioms bound
end Work
