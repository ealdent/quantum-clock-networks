import Onlywaves
import Sharpstates

/- **States that never change, for any law with a bounded additional energy.** The law `U₀` without the additional energy is known through one compact operator `A` (`Held`). It is the inverse of the energy behind `U₀`, raised by `m` and lowered by `B`. The law `U` has the additional energy `H`. Then the states that `U` only turns span everything (`dense`). Those with energies up to a bound span a space of finite dimension (`low`). If the whole space does not have finite dimension, there are such states with arbitrarily high energy (`above`). -/
namespace Raisedlaw
open scoped InnerProductSpace
open OneTime Inlight ContinuousLinearMap Sharpstates Module.End

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {A B H : V →L[ℂ] V} {m E : ℝ} {v : V}

/-- The state `v` has the sharp energy `E` under the law `U`: it only turns. -/
def Sharp (U : ℝ → V ≃ₗᵢ[ℂ] V) (E : ℝ) (v : V) : Prop := ∀ t, U t v = turn (-E * t) • v

/-- **The law `U₀` is held by a compact operator.** If `Q` is the energy behind `U₀`, then `A` is the inverse of `Q + m - B`. This is said here without the unbounded `Q`. -/
structure Holds (U₀ : ℝ → V ≃ₗᵢ[ℂ] V) (A B : V →L[ℂ] V) (m : ℝ) : Prop where
  sym : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ
  pos : ∀ x, 0 ≤ (⟪A x, x⟫_ℂ).re
  inj : ∀ x, A x = 0 → x = 0
  packs : Packs A
  symB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ
  com : ∀ x, A (B x) = B (A x)
  law : ∀ t x, A (U₀ t x) = U₀ t (A x)
  start : ∀ x, U₀ 0 x = x
  moves : ∀ w t, HasDerivAt (fun t => (U₀ t).symm (A w)) (Complex.I • (U₀ t).symm (w - (m : ℂ) • A w + B (A w))) t

/-- The path of `A w`, turned back evenly and seen from the law `U₀`. -/
theorem Holds.turned (h : Holds U₀ A B m) (E : ℝ) (w : V) (t : ℝ) : HasDerivAt (fun t => turn (-E * t) • (U₀ t).symm (A w)) ((turn (-E * t) * Complex.I) • (U₀ t).symm (w - (m : ℂ) • A w + B (A w) - (E : ℂ) • A w)) t := by
  refine ((Anyroom.turn_moves (-E) t).smul (h.moves w t)).congr_deriv ?_
  rw [map_sub _ (_ + _), map_smul _ (E : ℂ), smul_sub, smul_smul, smul_smul]
  push_cast
  module

variable [CompleteSpace V]

/-- If `v` is `A w` and `w` is what the energy without `H` and `B` makes of `v`, then `v` only turns. -/
theorem Holds.rests (h : Holds U₀ A B m) (hU : Evolves U₀ U fun _ => H) {w : V} (hv : A w = v) (e : w + (H + B) v = ((E + m : ℝ) : ℂ) • v) : Sharp U E v := fun t => by
  have q := Onlywaves.path hU (y := fun t => turn (-E * t) • (U₀ t).symm v) (x := v) (by
    show turn (-E * 0) • (U₀ 0).symm v = v
    rw [(Onlywaves.back_eq _ _ _).mpr (h.start v).symm, mul_zero, turn]
    simp) (fun t => by
    refine (hv ▸ h.turned E w t).congr_deriv ?_
    have k : w - (m : ℂ) • v + B v - (E : ℂ) • v = -H v := by
      have : w = ((E + m : ℝ) : ℂ) • v - (H + B) v := eq_sub_of_add_eq e
      rw [this, ContinuousLinearMap.add_apply]
      push_cast
      module
    subst hv
    rw [k, map_smul, LinearIsometryEquiv.apply_symm_apply, map_smul, map_smul, map_neg]
    module) t
  rw [q, map_smul, LinearIsometryEquiv.apply_symm_apply]

/-- The other way round: a state that only turns is `A w` for the right `w`. -/
theorem Holds.made (h : Holds U₀ A B m) (hU : Evolves U₀ U fun _ => H) (hv : Sharp U E v) : A (((E + m : ℝ) : ℂ) • v - (H + B) v) = v := by
  have zero : ∀ x, (U₀ 0).symm x = x := fun x => (Onlywaves.back_eq _ _ _).mpr (h.start x).symm
  have com : ∀ t x, A ((U₀ t).symm x) = (U₀ t).symm (A x) := fun t x => ((Onlywaves.back_eq _ _ _).mpr (by rw [← h.law, LinearIsometryEquiv.apply_symm_apply])).symm
  have d1 := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hU.moves v 0)
  have d2 := h.turned E v 0
  have e : (⇑(A.restrictScalars ℝ) ∘ fun t => (U₀ t).symm (U t v)) = fun t => turn (-E * t) • (U₀ t).symm (A v) := funext fun t => by
    show A ((U₀ t).symm (U t v)) = _
    rw [hv t, map_smul, map_smul, com]
  rw [e] at d1
  have k := d1.unique d2
  have t0 : turn (-E * 0) = 1 := by rw [mul_zero, turn]; simp
  rw [ContinuousLinearMap.coe_restrictScalars', zero, zero, hU.start, h.start, t0, one_mul, map_smul, neg_smul, ← smul_neg] at k
  have k' := smul_right_injective V Complex.I_ne_zero k
  rw [map_sub, map_smul, ContinuousLinearMap.add_apply, map_add, h.com]
  push_cast
  linear_combination (norm := module) k'

/-- A bounded operator that undoes `1 + P A`. -/
theorem undo {P : V →L[ℂ] V} (small : ‖P‖ * ‖A‖ < 1) : ∃ K : V →L[ℂ] V, (∀ x, K x + P (A (K x)) = x) ∧ ∀ x, K (x + P (A x)) = x := by
  have u := isUnit_one_sub_of_norm_lt_one (x := -(P * A)) (by rw [norm_neg]; exact (norm_mul_le _ _).trans_lt small)
  rw [sub_neg_eq_add] at u
  obtain ⟨K, h1, h2⟩ := isUnit_iff_exists.mp u
  exact ⟨K, fun x => DFunLike.congr_fun h1 x, fun x => DFunLike.congr_fun h2 x⟩

/-- **The sharp values of one compact quantity are the energies.** The operator `A K` is compact and symmetric, and it sends no state to zero. The state `v` has the energy `E` exactly if `A K` has the value `1 / (E + m)` in `v`. -/
theorem Holds.quantity (h : Holds U₀ A B m) (hU : Evolves U₀ U fun _ => H) (small : ‖H + B‖ * ‖A‖ < 1) :
    ∃ G : V →L[ℂ] V, (∀ x y, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ) ∧ Packs G ∧ (∀ x, G x = 0 → x = 0) ∧ (∀ E v, Sharp U E v → ((E + m : ℝ) : ℂ) • G v = v) ∧ ∀ (E : ℝ) (v : V), ((E + m : ℝ) : ℂ) • G v = v → Sharp U E v := by
  obtain ⟨K, k1, k2⟩ := undo small
  have symP : ∀ x y, ⟪(H + B) x, y⟫_ℂ = ⟪x, (H + B) y⟫_ℂ := fun x y => by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, h.symB]
    congr 1
    rw [← adjoint_inner_right, hU.sym 0]
  refine ⟨A.comp K, fun x y => ?_, fun r => (h.packs (‖K‖ * r)).subset ?_, fun x hx => ?_, fun E v hv => ?_, fun E v hv => ?_⟩
  · show ⟪A (K x), y⟫_ℂ = ⟪x, A (K y)⟫_ℂ
    conv_lhs => rw [← k1 y]
    conv_rhs => rw [← k1 x]
    rw [inner_add_left, inner_add_right, symP, h.sym]
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    exact ⟨K x, mem_closedBall_zero_iff.mpr ((K.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))), rfl⟩
  · have := k1 x
    have z : K x = 0 := h.inj _ hx
    rwa [z, map_zero, map_zero, add_zero, eq_comm] at this
  · have a := h.made hU hv
    have b := k2 (((E + m : ℝ) : ℂ) • v - (H + B) v)
    rw [a, sub_add_cancel, map_smul] at b
    show ((E + m : ℝ) : ℂ) • A (K v) = v
    rw [← map_smul, b, a]
  · refine h.rests hU (w := ((E + m : ℝ) : ℂ) • K v) (by rw [map_smul]; exact hv) ?_
    have hv' : ((E + m : ℝ) : ℂ) • A (K v) = v := hv
    have e : (H + B) v = ((E + m : ℝ) : ℂ) • (H + B) (A (K v)) := by rw [← map_smul, hv']
    rw [e, ← smul_add, k1 v]

/-- **The states that never change span everything.** -/
theorem Holds.dense (h : Holds U₀ A B m) (hU : Evolves U₀ U fun _ => H) (small : ‖H + B‖ * ‖A‖ < 1) : (Submodule.span ℂ {v | ∃ E : ℝ, Sharp U E v}).topologicalClosure = ⊤ := by
  obtain ⟨G, sym, packs, inj, -, back⟩ := h.quantity hU small
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff, ← complete sym packs]
  refine Submodule.orthogonal_le (iSup_le fun μ v hv => ?_)
  by_cases v0 : v = 0
  · rw [v0]; exact Submodule.zero_mem _
  have e : G v = μ • v := mem_eigenspace_iff.mp hv
  have μ0 : μ ≠ 0 := fun z => v0 (inj v (by rw [e, z, zero_smul]))
  have real : (starRingEnd ℂ) μ = μ := LinearMap.IsSymmetric.conj_eigenvalue_eq_self (T := (G : V →ₗ[ℂ] V)) sym (hasEigenvalue_of_hasEigenvector ⟨hv, v0⟩)
  have re : ((μ.re : ℝ) : ℂ) = μ := Complex.conj_eq_iff_re.mp real
  refine Submodule.subset_span ⟨μ.re⁻¹ - m, back _ v ?_⟩
  rw [sub_add_cancel, Complex.ofReal_inv, re, e, inv_smul_smul₀ μ0]

/-- No energy is far below zero. -/
theorem Holds.floor (h : Holds U₀ A B m) (hU : Evolves U₀ U fun _ => H) (hv : Sharp U E v) (v0 : v ≠ 0) : -‖H + B‖ ≤ E + m := by
  obtain ⟨w, hw⟩ : ∃ w, w = ((E + m : ℝ) : ℂ) • v - (H + B) v := ⟨_, rfl⟩
  have a : A w = v := by rw [hw]; exact h.made hU hv
  have p := h.pos w
  rw [a, hw, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re] at p
  have e : (((E + m : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2).re = (E + m) * ‖v‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have q : -(⟪v, (H + B) v⟫_ℂ).re ≤ ‖H + B‖ * ‖v‖ ^ 2 := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
    calc ‖v‖ * ‖(H + B) v‖ ≤ ‖v‖ * (‖H + B‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((H + B).le_opNorm v) (norm_nonneg _)
      _ = ‖H + B‖ * ‖v‖ ^ 2 := by ring
  have p' : 0 ≤ (E + m) * ‖v‖ ^ 2 - (⟪v, (H + B) v⟫_ℂ).re := e ▸ p
  have n : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr v0) 2
  nlinarith

/-- **The states that never change and have energies up to `E₀` span a space of finite dimension.** -/
theorem Holds.low (h : Holds U₀ A B m) (hU : Evolves U₀ U fun _ => H) (small : ‖H + B‖ * ‖A‖ < 1) (E₀ : ℝ) : FiniteDimensional ℂ (Submodule.span ℂ {v | ∃ E : ℝ, E ≤ E₀ ∧ Sharp U E v}) := by
  obtain ⟨G, sym, packs, -, sharp, -⟩ := h.quantity hU small
  have L0 : 0 < |E₀ + m| + ‖H + B‖ + 1 := by positivity
  have := few sym packs (inv_pos.mpr L0)
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ μ : {μ : ℂ // (|E₀ + m| + ‖H + B‖ + 1)⁻¹ ≤ ‖μ‖}, eigenspace (G : V →ₗ[ℂ] V) μ) (Submodule.span_le.mpr ?_)
  rintro v ⟨E, hE, hv⟩
  by_cases v0 : v = 0
  · rw [v0]; exact Submodule.zero_mem _
  have e := sharp E v hv
  have n0 : ((E + m : ℝ) : ℂ) ≠ 0 := fun z => v0 (by rw [← e, z, zero_smul])
  have n1 : E + m ≠ 0 := by exact_mod_cast n0
  have bound : |E + m| ≤ |E₀ + m| + ‖H + B‖ + 1 := by
    have := h.floor hU hv v0
    have := le_abs_self (E₀ + m)
    have := abs_nonneg (E₀ + m)
    have := norm_nonneg (H + B)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine Submodule.mem_iSup_of_mem ⟨((E + m : ℝ) : ℂ)⁻¹, ?_⟩ (mem_eigenspace_iff.mpr ?_)
  · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ (abs_pos.mpr n1) bound
  · show G v = ((E + m : ℝ) : ℂ)⁻¹ • v
    conv_rhs => rw [← e]
    rw [inv_smul_smul₀ n0]

/-- **There are states of arbitrarily high energy that never change**, if the whole space does not have finite dimension. -/
theorem Holds.above (h : Holds U₀ A B m) (hU : Evolves U₀ U fun _ => H) (small : ‖H + B‖ * ‖A‖ < 1) (large : ¬ FiniteDimensional ℂ V) (E₀ : ℝ) : ∃ E : ℝ, E₀ ≤ E ∧ ∃ v : V, ‖v‖ = 1 ∧ Sharp U E v := by
  by_contra none
  push_neg at none
  have fin := h.low hU small E₀
  have le : Submodule.span ℂ {v | ∃ E : ℝ, Sharp U E v} ≤ Submodule.span ℂ {v | ∃ E : ℝ, E ≤ E₀ ∧ Sharp U E v} := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨E, hv⟩
    by_cases hE : E ≤ E₀
    · exact Submodule.subset_span ⟨E, hE, hv⟩
    by_cases v0 : v = 0
    · rw [v0]; exact Submodule.zero_mem _
    refine absurd (fun t => ?_) (none E (not_le.mp hE).le (((‖v‖ : ℝ) : ℂ)⁻¹ • v) ?_)
    · rw [map_smul, hv t, smul_comm]
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr v0)]
  have top := Submodule.topologicalClosure_minimal _ le (Submodule.closed_of_finiteDimensional _)
  rw [h.dense hU small, top_le_iff] at top
  rw [top] at fin
  exact large (Submodule.topEquiv.finiteDimensional)

#print axioms Holds.turned
#print axioms Holds.rests
#print axioms Holds.made
#print axioms undo
#print axioms Holds.quantity
#print axioms Holds.dense
#print axioms Holds.floor
#print axioms Holds.low
#print axioms Holds.above
end Raisedlaw
