import ModularTime.SplitBarrier

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Evolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D C L : H →L[ℂ] H} {k r : ℝ}
variable {b : Band L}

/-- The form estimate, with a constant independent of the band parameters. -/
theorem High.graphForm (f : High D C b r) (h : Leg D C L k)
    (x : H) (hx : x ∈ b.S) (y : H) (hy : y ∈ b.S) :
    2 * ‖⟪x,D (L (L y))⟫_ℂ‖ ≤ (8*k+19*r)*(‖x‖^2+‖y‖^2) := by
  have i := b.leg x hx
  have j := b.leg y hy
  have p := f.uniform h _ (f.in_band _ i) _ (f.in_band _ j)
  rw [← f.support _ i _ j] at p
  have z := f.r0
  have l := h.k0
  have t := p.trans (mul_le_mul_of_nonneg_left (add_le_add
      (f.price x hx) (f.price y hy)) (by positivity))
  have d := crude f.r0 f.smallD b.low
  have u := d _ i _ j
  rw [ContinuousLinearMap.sub_apply,inner_sub_right] at u
  have a := h.anticommutator b _ i _ j
  have e := add_le_add (b.dissipate x hx) (b.dissipate y hy)
  linarith [norm_sub_norm_le ⟪L x,D (L y)⟫_ℂ ⟪L x,f.D₀ (L y)⟫_ℂ,
    mul_le_mul_of_nonneg_left e l,mul_le_mul_of_nonneg_left e z,h.move x y]

theorem norm_from_form {F : H →L[ℂ] H} {a : ℝ} (a0 : 0 ≤ a)
    (p : ∀ x y : H, 2 * ‖⟪x,F y⟫_ℂ‖ ≤ a * (‖x‖^2+‖y‖^2)) : ‖F‖ ≤ a := by
  apply F.opNorm_le_bound a0
  intro y
  have f : ‖⟪F y,F y⟫_ℂ‖ = ‖F y‖^2 := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
      (norm_nonneg _)]
  rcases a0.eq_or_lt with e|e
  · have t := p (F y) y
    rw [f] at t
    rw [← e,zero_mul] at t ⊢
    nlinarith
  have t := p (F y) ((a:ℂ) • y)
  rw [map_smul,inner_smul_right,norm_mul,f,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg a0] at t
  have q : ‖F y‖^2 ≤ (a*‖y‖)^2 := by
    apply le_of_mul_le_mul_left _ e
    linarith
  nlinarith [norm_nonneg (F y),mul_nonneg a0 (norm_nonneg y)]

/-- A family of bounded energy bands covering a dense set of pairs suffices.
All spectral identities and tensor slice expansions used are explicit in
Band and High. No relation is required among the sizes of different bands. -/
theorem graph (h : Leg D C L k) (r0 : 0 ≤ r)
    (bands : ∃ S : Set H, Dense S ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ b : Band L,
      x ∈ b.S ∧ y ∈ b.S ∧ Nonempty (High D C b r)) :
    ‖D.comp (L.comp L)‖ ≤ 8*k+19*r := by
  obtain ⟨S,hd,bands⟩ := bands
  have k0 := h.k0
  refine norm_from_form (by positivity) ?_
  intro x y
  let goal := fun u v : H =>
    2 * ‖⟪u,D (L (L v))⟫_ℂ‖ ≤ (8*k+19*r)*(‖u‖^2+‖v‖^2)
  have left : ∀ u ∈ S, goal u y := by
    intro u hu
    have closed : IsClosed {v | goal u v} := by
      unfold goal
      exact isClosed_le (by fun_prop) (by fun_prop)
    apply closure_minimal _ closed (hd y)
    intro v hv
    obtain ⟨b,p,q,⟨f⟩⟩ := bands u hu v hv
    exact f.graphForm h u p v q
  have closed : IsClosed {u | goal u y} := by
    unfold goal
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (fun u hu => left u hu) closed (hd x)

end ModularTime.Comparison.Evolution
end
