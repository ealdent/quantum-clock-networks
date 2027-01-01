import Fieldbalance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- **The energy of a state from one size of space to the next, for one size and interacting fields.**

There is one common size `a` of space and a field with the values `f x` at `n` places. The state solves the usual equation without time (`Strongweak.Solves`) with the metric `diag (-1, 1, …, 1)`, `K⁻² (∑ Ψ_xx - Ψ_aa) = V Ψ + 2 K⁻¹ E Ψ`. The potential `V` can depend on all field values together, so the fields can act on each other. It has to be positive, and the slopes of `V` and `E` in the size have to be at most a fixed number times `V` (`Tame`).

**What is proved.** Let the state be zero for large fields at one size `a₀`, and let its momenta along the field be bounded there (`Starts`). Then for all large `K` it is zero where the field is larger than `R₀ + |a - a₀|`, and the state with its slopes between the sizes `α` and `β` is at most `L` times the state between `α'` and `β'` (`flow`). `L` does not depend on `K` and not on the state. `for_most` gives the two conditions of `Mostgood.most_follow` in the form in which they stand there. The potential of relativity with a positive constant `Λ`, a mass and differences between the places satisfies the conditions (`well_tame`).

**What this does not show.** It is not shown that solutions exist. The condition at the one size `a₀` stays. There is one size for all places, and the number of places is finite. `L` and the least `K` depend on the number of places, and no good value is given. Nothing is shown if the potential is negative or zero somewhere between `α` and `β`. -/
namespace Fieldflow
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldenergy Fieldslopes Fieldbalance Strongweak

variable {n : ℕ}

/-! ### Part A. Boxes -/

/-- The sizes from `a` to `b` and the field values up to `r` at each place. -/
def box (n : ℕ) (a b r : ℝ) : Set (Fin (n + 1) → ℝ) := {q | q 0 ∈ Icc a b ∧ ∀ x : Fin n, |q x.succ| ≤ r}

/-- A box is closed and bounded. -/
theorem box_compact (a b r : ℝ) : IsCompact (box n a b r) := by
  have : box n a b r = Icc (join a fun _ => -r) (join b fun _ => r) := by
    ext q
    simp only [box, mem_setOf_eq, mem_Icc, Pi.le_def, Fin.forall_fin_succ, join_zero, join_succ, abs_le, forall_and]
    tauto
  rw [this]
  exact isCompact_Icc

/-- The ball of field values, place by place. -/
theorem ball_iff {r : ℝ} (r0 : 0 ≤ r) (f : Fin n → ℝ) : f ∈ Metric.closedBall 0 r ↔ ∀ x, |f x| ≤ r := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg r0]; rfl

/-- **A sum over a box, first over the field values and then over the sizes.** -/
theorem box_sum {a b r : ℝ} (r0 : 0 ≤ r) {g : (Fin (n + 1) → ℝ) → ℝ} (cg : Continuous g) : ∫ q in box n a b r, g q = ∫ c in Icc a b, ∫ f in Metric.closedBall 0 r, g (join c f) := by
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have e : box n a b r = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 ⁻¹' (Icc a b ×ˢ Metric.closedBall 0 r) := by
    ext q
    refine and_congr Iff.rfl ?_
    exact (ball_iff r0 fun x => q x.succ).symm
  have c : Continuous fun p : ℝ × (Fin n → ℝ) => g (join p.1 p.2) := by fun_prop
  have := mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) (fun p : ℝ × (Fin n → ℝ) => g (join p.1 p.2)) (Icc a b ×ˢ Metric.closedBall 0 r)
  rw [← e] at this
  refine Eq.trans (setIntegral_congr_fun (box_compact a b r).measurableSet fun q _ => ?_) (this.trans (setIntegral_prod _ (c.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _)))))
  exact congrArg g (join_all q).symm

/-! ### Part B. The equation of one size and interacting fields -/

/-- The metric: the size has the other sign than the fields. -/
def flat (n : ℕ) (_ : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : ℝ := if i = j then if i = 0 then -1 else 1 else 0

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **What is asked of the potential `V` and the energy `E` of the content.** Both have a continuous slope. For sizes from `α` to `β` the potential is at least `v > 0`, `E` is self-adjoint, and the slope of `V` in the size, `E` and the slope of `E` in the size are at most `C` times `V`. The potential can depend on all field values together. -/
structure Tame (α β v C : ℝ) (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) : Prop where
  low : 0 < v
  smoothV : ContDiff ℝ 1 V
  smoothE : ContDiff ℝ 1 E
  self : ∀ q, q 0 ∈ Icc α β → ∀ u w, ⟪E q u, w⟫_ℂ = ⟪u, E q w⟫_ℂ
  pos : ∀ q, q 0 ∈ Icc α β → v ≤ V q
  rateV : ∀ q, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ C * V q
  sizeE : ∀ q, q 0 ∈ Icc α β → ‖E q‖ ≤ C * V q
  rateE : ∀ q, q 0 ∈ Icc α β → ‖fderiv ℝ E q (along 0)‖ ≤ C * V q

/-- The number `C` is not negative. -/
theorem Tame.grow {α β v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) {a : ℝ} (ha : a ∈ Icc α β) : 0 ≤ C := by
  have h1 := (abs_nonneg _).trans (T.rateV (join a 0) ha)
  exact nonneg_of_mul_nonneg_left h1 (T.low.trans_le (T.pos (join a 0) ha))

/-- The potential and the energy of the content together, as a real map. -/
noncomputable def both (κ : ℝ) (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (q : Fin (n + 1) → ℝ) : W →L[ℝ] W := V q • ContinuousLinearMap.id ℝ W + (2 * κ) • ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ (E q)

/-- Its slope in the size. -/
noncomputable def both₁ (κ : ℝ) (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (q : Fin (n + 1) → ℝ) : W →L[ℝ] W := fderiv ℝ V q (along 0) • ContinuousLinearMap.id ℝ W + (2 * κ) • ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ (fderiv ℝ E q (along 0))

/-- What this map does. -/
theorem both_apply (κ : ℝ) (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (q : Fin (n + 1) → ℝ) (u : W) : both κ V E q u = V q • u + (2 * κ) • E q u := rfl

/-- A function with a continuous derivative has slopes along the axes. -/
theorem along_slope {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : (Fin (n + 1) → ℝ) → X} (s : ContDiff ℝ 1 g) (i : Fin (n + 1)) : Slope (along i) g fun q => fderiv ℝ g q (along i) := fun q => by
  have d : HasFDerivAt g (fderiv ℝ g q) (q + (0 : ℝ) • along i) := by
    rw [zero_smul, add_zero]
    exact (s.differentiable le_rfl q).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => q + t • along i) (along i) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (along i)).const_add q
  exact d.comp_hasDerivAt 0 l

/-- A real product with an energy is at most the size of this energy. -/
theorem re_le (A : W →L[ℂ] W) (u : W) : |(⟪u, A u⟫_ℂ).re| ≤ ‖A‖ * ‖u‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm u (A u)).trans ?_)
  have := mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg u)
  linarith

/-- The real product with the potential and the energy together. -/
theorem re_both (c κ : ℝ) (A : W →L[ℂ] W) (u : W) : (⟪u, c • u + (2 * κ) • A u⟫_ℂ).re = c * ‖u‖ ^ 2 + 2 * κ * (⟪u, A u⟫_ℂ).re := by
  rw [← Complex.coe_smul c, ← Complex.coe_smul (2 * κ), inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **The conditions on `V` and `E` give the conditions of the energy estimate,** if `κ = K⁻¹` is small. -/
theorem Tame.firm {α β v C κ : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (C0 : 0 ≤ C) (κ0 : 0 < κ) (κ1 : 4 * κ * C ≤ 1) :
    letI := InnerProductSpace.complexToReal (G := W)
    Firm α β (v / 2) (2 * C + 1) (both κ V E) (both₁ κ V E) := by
  letI := InnerProductSpace.complexToReal (G := W)
  have V0 : ∀ q, q 0 ∈ Icc α β → 0 < V q := fun q hq => T.low.trans_le (T.pos q hq)
  have low : ∀ q, q 0 ∈ Icc α β → ∀ u, V q / 2 * ‖u‖ ^ 2 ≤ V q * ‖u‖ ^ 2 + 2 * κ * (⟪u, E q u⟫_ℂ).re := fun q hq u => by
    have h1 := (abs_le.mp ((re_le (E q) u).trans (mul_le_mul_of_nonneg_right (T.sizeE q hq) (sq_nonneg _)))).1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ)
    have h3 := mul_le_mul_of_nonneg_right κ1 (mul_nonneg (V0 q hq).le (sq_nonneg ‖u‖))
    linarith
  refine ⟨half_pos T.low, by positivity, ?_, ?_, fun q => ?_, fun q hq u w => ?_, fun q hq u => ?_, fun q hq u => ?_⟩
  · exact (T.smoothV.continuous.smul continuous_const).add (((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).continuous.comp T.smoothE.continuous).const_smul (2 * κ))
  · exact (((T.smoothV.continuous_fderiv le_rfl).clm_apply continuous_const).smul continuous_const).add (((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).continuous.comp ((T.smoothE.continuous_fderiv le_rfl).clm_apply continuous_const)).const_smul (2 * κ))
  · exact ((along_slope T.smoothV 0 q).smul_const _).add (((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (along_slope T.smoothE 0 q)).const_smul (2 * κ))
  · show (⟪V q • u + (2 * κ) • E q u, w⟫_ℂ).re = (⟪u, V q • w + (2 * κ) • E q w⟫_ℂ).re
    simp only [← Complex.coe_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, T.self q hq u w]
  · show v / 2 * ‖u‖ ^ 2 ≤ (⟪u, V q • u + (2 * κ) • E q u⟫_ℂ).re
    rw [re_both]
    exact (mul_le_mul_of_nonneg_right (by linarith [T.pos q hq]) (sq_nonneg _)).trans (low q hq u)
  · show |(⟪u, fderiv ℝ V q (along 0) • u + (2 * κ) • fderiv ℝ E q (along 0) u⟫_ℂ).re| ≤ (2 * C + 1) * (⟪u, V q • u + (2 * κ) • E q u⟫_ℂ).re
    rw [re_both, re_both]
    have h0 := low q hq u
    have h1 := (re_le (fderiv ℝ E q (along 0)) u).trans (mul_le_mul_of_nonneg_right (T.rateE q hq) (sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ)
    have h3 := mul_le_mul_of_nonneg_right κ1 (mul_nonneg (V0 q hq).le (sq_nonneg ‖u‖))
    have h4 := mul_le_mul_of_nonneg_right (T.rateV q hq) (sq_nonneg ‖u‖)
    have h5 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * C + 1)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (2 * κ), abs_of_nonneg (sq_nonneg ‖u‖), abs_of_pos (by positivity : 0 < 2 * κ)]
    linarith

/-- The state of the usual equation has two slopes. -/
theorem state_twice {K : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}
    (so : Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂) :
    letI := InnerProductSpace.complexToReal (G := W)
    Twice Ψ Ψ₁ Ψ₂ := by
  letI := InnerProductSpace.complexToReal (G := W)
  exact ⟨continuousOn_univ.mp so.cont, fun i => continuousOn_univ.mp (so.cont₁ i), fun i j => continuousOn_univ.mp (so.cont₂ i j), fun i q => so.slope i q (mem_univ q), fun i j q => so.slope₁ i j q (mem_univ q)⟩

/-- The usual equation is the equation of the energy estimate. -/
theorem state_holds {K : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}
    (so : Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂) (q : Fin (n + 1) → ℝ) :
    letI := InnerProductSpace.complexToReal (G := W)
    Holds K⁻¹ (both K⁻¹ V E) Ψ Ψ₂ 0 q := by
  letI := InnerProductSpace.complexToReal (G := W)
  have e := so.equation q (mem_univ q)
  have s : ∑ i, ∑ j, (flat n q i j : ℂ) • Ψ₂ i j q = ∑ x : Fin n, Ψ₂ x.succ x.succ q - Ψ₂ 0 0 q := by
    have each : ∀ i, ∑ j, (flat n q i j : ℂ) • Ψ₂ i j q = ((if i = 0 then -1 else 1 : ℝ) : ℂ) • Ψ₂ i i q := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [flat, hj.symm]) (by simp)]
      simp [flat]
    simp only [each, Fin.sum_univ_succ, Fin.succ_ne_zero, if_true, if_false]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
    abel
  rw [s] at e
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero, mul_zero, add_zero] at e
  show K⁻¹ ^ 2 • (∑ x : Fin n, Ψ₂ x.succ x.succ q - Ψ₂ 0 0 q) = V q • Ψ q + (2 * K⁻¹) • E q (Ψ q) + 0
  rw [add_zero, ← Complex.coe_smul (K⁻¹ ^ 2), ← Complex.coe_smul (V q), ← Complex.coe_smul (2 * K⁻¹)]
  push_cast
  exact e

/-- **On a bounded set the potential and the energy of the content have bounds that do not depend on `κ`.** -/
theorem Tame.bounds {α β v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) {r : ℝ} (r0 : 0 ≤ r) :
    letI := InnerProductSpace.complexToReal (G := W)
    ∃ M b : ℝ, 0 ≤ b ∧ ∀ κ, 0 < κ → κ ≤ 1 →
      (∀ x : Fin n, ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 1), ∀ h : ℝ, |h| ≤ 1 → ‖both κ V E (join a f + h • along x.succ) - both κ V E (join a f)‖ ≤ M * |h|) ∧
      ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 1), ∀ u : W, ⟪u, both κ V E (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2 := by
  letI := InnerProductSpace.complexToReal (G := W)
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin (n + 1) → ℝ), S = Icc (join α fun _ => -(r + 2)) (join β fun _ => r + 2) := ⟨_, rfl⟩
  have cS : IsCompact S := hS ▸ isCompact_Icc
  have vS : Convex ℝ S := hS ▸ convex_Icc _ _
  have mem : ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 2), join a f ∈ S := fun a ha f hf => by
    have := (ball_iff (by linarith) f).mp hf
    rw [hS]
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, join_zero, join_succ]
    exact ⟨⟨ha.1, fun x => (abs_le.mp (this x)).1⟩, ha.2, fun x => (abs_le.mp (this x)).2⟩
  obtain ⟨m₁, h₁⟩ := cS.exists_bound_of_continuousOn (T.smoothV.continuous_fderiv le_rfl).continuousOn
  obtain ⟨m₂, h₂⟩ := cS.exists_bound_of_continuousOn (T.smoothE.continuous_fderiv le_rfl).continuousOn
  obtain ⟨b₁, l₁⟩ := cS.exists_bound_of_continuousOn T.smoothV.continuous.continuousOn
  obtain ⟨b₂, l₂⟩ := cS.exists_bound_of_continuousOn T.smoothE.continuous.continuousOn
  refine ⟨m₁ + 2 * m₂, |b₁| + 2 * |b₂|, by positivity, fun κ κ0 κ1 => ⟨fun x a ha f hf h hh => ?_, fun a ha f hf u => ?_⟩⟩
  · have p : join a f ∈ S := mem a ha f (Metric.closedBall_subset_closedBall (by linarith) hf)
    have e : ‖h • (along x : Fin n → ℝ)‖ = |h| := by rw [norm_smul, along, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    have p' : join a f + h • along x.succ ∈ S := by
      rw [join_place]
      refine mem a ha _ (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans ?_))
      rw [e]
      linarith [mem_closedBall_zero_iff.mp hf]
    have e' : ‖(join a f + h • along x.succ) - join a f‖ = |h| := by rw [add_sub_cancel_left, norm_smul, along, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    have d₁ := vS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ => T.smoothV.differentiable le_rfl y) h₁ p p'
    have d₂ := vS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ => T.smoothE.differentiable le_rfl y) h₂ p p'
    rw [e'] at d₁ d₂
    have pos₂ := (norm_nonneg _).trans d₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := (norm_nonneg _).trans d₁; linarith) fun u => ?_
    have s : (both κ V E (join a f + h • along x.succ) - both κ V E (join a f)) u = (V (join a f + h • along x.succ) - V (join a f)) • u + (2 * κ) • (E (join a f + h • along x.succ) - E (join a f)) u := by
      rw [ContinuousLinearMap.sub_apply, both_apply, both_apply, ContinuousLinearMap.sub_apply, sub_smul, smul_sub]
      abel
    rw [s]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs (2 * κ), abs_of_pos (by positivity : 0 < 2 * κ)]
    have q₁ := mul_le_mul_of_nonneg_right d₁ (norm_nonneg u)
    have q₂ := mul_le_mul ((E (join a f + h • along x.succ) - E (join a f)).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right d₂ (norm_nonneg u))) κ1 κ0.le (mul_nonneg pos₂ (norm_nonneg u))
    linarith
  · have p : join a f ∈ S := mem a ha f (Metric.closedBall_subset_closedBall (by linarith) hf)
    show (⟪u, V (join a f) • u + (2 * κ) • E (join a f) u⟫_ℂ).re ≤ _
    rw [re_both]
    have q₁ := mul_le_mul_of_nonneg_right (((le_abs_self _).trans (l₁ _ p)).trans (le_abs_self b₁)) (sq_nonneg ‖u‖)
    have q₂ := ((le_abs_self _).trans (re_le (E (join a f)) u)).trans (mul_le_mul_of_nonneg_right ((l₂ _ p).trans (le_abs_self b₂)) (sq_nonneg ‖u‖))
    have q₃ : κ * (⟪u, E (join a f) u⟫_ℂ).re ≤ |b₂| * ‖u‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left q₂ κ0.le).trans ?_
      exact mul_le_of_le_one_left (by positivity) κ1
    linarith

/-! ### Part C. The theorem -/

/-- **What is asked of the state at the one size `a₀`.** The state and its slope in the size are zero where the field is larger than `R₀`, and the momenta along the field are bounded: their squares are at most `P ^ 2` times the state and its slopes. Nothing is asked at another size. -/
structure Starts (K a₀ R₀ P : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) : Prop where
  data : ∀ f : Fin n → ℝ, R₀ ^ 2 < ∑ x, f x ^ 2 → Ψ (join a₀ f) = 0 ∧ Ψ₁ 0 (join a₀ f) = 0
  momenta : ∑ x : Fin n, ∫ f : Fin n → ℝ, K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f : Fin n → ℝ, (K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 + ‖Ψ (join a₀ f)‖ ^ 2)

/-- Outside a box the field is large. -/
theorem large {r : ℝ} (r0 : 0 ≤ r) {f : Fin n → ℝ} (hf : f ∉ Metric.closedBall 0 r) : r < √(∑ x, f x ^ 2) := by
  rw [ball_iff r0] at hf
  push_neg at hf
  obtain ⟨x, hx⟩ := hf
  refine hx.trans_le (Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

/-- **The state is zero where the field is larger than `R₀ + |a - a₀|`.** -/
theorem zero_far {α β v C K a₀ R₀ P : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (C0 : 0 ≤ C) (K0 : 0 < K) (K1 : 4 * C ≤ K) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀)
    {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (so : Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂) (st : Starts K a₀ R₀ P Ψ Ψ₁ Ψ₂)
    {q : Fin (n + 1) → ℝ} (hq : q 0 ∈ Icc α β) (out : R₀ + |q 0 - a₀| < √(∑ x : Fin n, q x.succ ^ 2)) : Ψ q = 0 ∧ ∀ i, Ψ₁ i q = 0 := by
  letI := InnerProductSpace.complexToReal (G := W)
  have small : 4 * K⁻¹ * C ≤ 1 := by
    rw [mul_right_comm, ← div_eq_mul_inv, div_le_one K0]; exact K1
  exact outside (T.firm C0 (inv_pos.mpr K0) small) (inv_pos.mpr K0) (state_twice so) (fun q _ => state_holds so q) h₀ st.data R0 hq out

/-- What is zero outside a smaller ball has the same sum over a larger one. -/
theorem same_ball {r s : ℝ} (rs : r ≤ s) {g : (Fin n → ℝ) → ℝ} (z : ∀ f ∉ Metric.closedBall 0 r, g f = 0) : ∫ f in Metric.closedBall 0 s, g f = ∫ f in Metric.closedBall 0 r, g f := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z, setIntegral_eq_integral_of_forall_compl_eq_zero fun f hf => z f fun h => hf (Metric.closedBall_subset_closedBall rs h)]

/-- **The energy of a state from one size of space to the next.** There is one size and there are `n` field values that act on each other in any way, with a positive potential. Let the state solve the equation without time, and let it be bounded at the one size `a₀`: zero for large fields, and with bounded momenta. Then for all large `K`:
it is zero where the field is larger than `R₀ + |a - a₀|`, and all of it between the sizes `α` and `β`, with its slopes, is at most `L` times the state between the sizes `α'` and `β'`. The numbers `L` and `K₀` do not depend on `K` and not on the state. -/
theorem flow [CompleteSpace W] {α β α' β' a₀ R₀ P v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (h₀ : a₀ ∈ Icc α β) (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (R0 : 0 ≤ R₀) :
    ∃ L K₀ : ℝ, 0 ≤ L ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Starts K a₀ R₀ P Ψ Ψ₁ Ψ₂ →
      (∀ q, q 0 ∈ Icc α β → R₀ + |q 0 - a₀| < √(∑ x : Fin n, q x.succ ^ 2) → Ψ q = 0 ∧ ∀ i, Ψ₁ i q = 0) ∧
      ∫ q in box n α β (R₀ + (β - α)), (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box n α' β' (R₀ + (β - α)), ‖Ψ q‖ ^ 2 := by
  letI := InnerProductSpace.complexToReal (G := W)
  have C0 := T.grow h₀
  have αβ : α ≤ β := h₀.1.trans h₀.2
  obtain ⟨r, hr⟩ : ∃ r, r = R₀ + (β - α) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; linarith
  obtain ⟨M, b, b0, bd⟩ := T.bounds r0
  obtain ⟨L, κ₁, L0, κ₁0, main⟩ := held (n := n) (W := W) (C := 2 * C + 1) (r := r) (M := M) (b := b) (P := P) hα w hβ (half_pos T.low) b0
  refine ⟨(β - α) * L, max 1 (max (4 * C) κ₁⁻¹), by have := sub_nonneg.mpr αβ; positivity, le_max_left _ _, fun K hK Ψ Ψ₁ Ψ₂ so st => ?_⟩
  have K1 : 1 ≤ K := (le_max_left _ _).trans hK
  have K0 : 0 < K := by linarith
  have K2 : 4 * C ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have K3 : κ₁⁻¹ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have small : 4 * K⁻¹ * C ≤ 1 := by
    rw [mul_right_comm, ← div_eq_mul_inv, div_le_one K0]; exact K2
  have far := fun q hq out => zero_far T C0 K0 K2 h₀ R0 so st (q := q) hq out
  refine ⟨far, ?_⟩
  have t := state_twice so
  have out : ∀ a ∈ Icc α β, ∀ f ∉ Metric.closedBall (0 : Fin n → ℝ) r, Ψ (join a f) = 0 ∧ ∀ i, Ψ₁ i (join a f) = 0 := fun a ha f hf => far (join a f) ha (lt_of_le_of_lt (by
    have : |a - a₀| ≤ β - α := abs_sub_le_iff.mpr ⟨by linarith [ha.2, h₀.1], by linarith [ha.1, h₀.2]⟩
    rw [hr]
    exact add_le_add le_rfl this) (large r0 hf))
  have good : Good α β (v / 2) (2 * C + 1) K⁻¹ r M b (both K⁻¹ V E) (both₁ K⁻¹ V E) Ψ Ψ₁ Ψ₂ :=
    ⟨inv_pos.mpr K0, T.firm C0 (inv_pos.mpr K0) small, t, fun q _ => state_holds so q, out, (bd _ (inv_pos.mpr K0) (inv_le_one_of_one_le₀ K1)).1, (bd _ (inv_pos.mpr K0) (inv_le_one_of_one_le₀ K1)).2⟩
  have z₂ : ∀ f ∉ Metric.closedBall (0 : Fin n → ℝ) (r + 1), ∀ i (x : Fin n), Ψ₂ i x.succ (join a₀ f) = 0 := fun f hf i x => by
    have sl : HasDerivAt (fun t : ℝ => Ψ₁ i (join a₀ (f + t • along x))) (Ψ₂ i x.succ (join a₀ f)) 0 := by simpa only [join_place] using so.slope₁ i x.succ (join a₀ f) (mem_univ _)
    exact slope_out (g := fun f => Ψ₁ i (join a₀ f)) sl (Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hf) fun p hp => (good.far h₀ hp).2 i)
  have mom : ∑ x : Fin n, ∫ f in Metric.closedBall 0 (r + 1), K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f in Metric.closedBall 0 (r + 1), full K⁻¹ Ψ Ψ₁ (join a₀ f) := by
    have e1 : ∀ x : Fin n, ∫ f in Metric.closedBall 0 (r + 1), K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 = ∫ f : Fin n → ℝ, K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 := fun x =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun f hf => by simp [z₂ f hf]
    have e2 : ∫ f in Metric.closedBall 0 (r + 1), full K⁻¹ Ψ Ψ₁ (join a₀ f) = ∫ f : Fin n → ℝ, full K⁻¹ Ψ Ψ₁ (join a₀ f) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun f hf => by simp [full, (good.far h₀ hf).1, (good.far h₀ hf).2]
    simp only [e1, e2]
    exact st.momenta
  have each := main K⁻¹ _ _ Ψ Ψ₁ Ψ₂ (inv_le_of_inv_le₀ κ₁0 K3) good a₀ h₀ mom
  have cf : Continuous (full K⁻¹ Ψ Ψ₁) := full_cont t.cont t.cont₁
  have cn : Continuous fun q => ‖Ψ q‖ ^ 2 := t.cont.norm.pow 2
  have sh : ∀ q, ‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 = full K⁻¹ Ψ Ψ₁ q := fun q => by
    simp only [full, norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    ring
  simp only [sh]
  rw [← hr, box_sum r0 cf, box_sum r0 cn]
  have right : ∫ a in Icc α' β', ∫ f in Metric.closedBall 0 r, ‖Ψ (join a f)‖ ^ 2 = ∫ a in α'..β', ∫ f in Metric.closedBall 0 (r + 1), ‖Ψ (join a f)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le w.le, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun a ha => (same_ball (by linarith) fun f hf => ?_).symm
    rw [(out a ⟨hα.trans ha.1, ha.2.trans hβ⟩ f hf).1, norm_zero, zero_pow two_ne_zero]
  rw [right]
  have left : ∀ a ∈ Icc α β, ∫ f in Metric.closedBall 0 r, full K⁻¹ Ψ Ψ₁ (join a f) ≤ L * ∫ a in α'..β', ∫ f in Metric.closedBall 0 (r + 1), ‖Ψ (join a f)‖ ^ 2 := fun a ha => by
    rw [← same_ball (show r ≤ r + 1 by linarith) fun f hf => by simp [full, (out a ha f hf).1, (out a ha f hf).2]]
    exact each a ha
  have i₁ : IntegrableOn (fun a => ∫ f in Metric.closedBall 0 r, full K⁻¹ Ψ Ψ₁ (join a f)) (Icc α β) := (slice_cont (isCompact_closedBall 0 r) cf).continuousOn.integrableOn_compact isCompact_Icc
  have i₂ : IntegrableOn (fun _ : ℝ => L * ∫ a in α'..β', ∫ f in Metric.closedBall 0 (r + 1), ‖Ψ (join a f)‖ ^ 2) (Icc α β) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have le := setIntegral_mono_on i₁ i₂ measurableSet_Icc left
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr αβ), ← mul_assoc] at le
  exact le

/-- **The two conditions of `Mostgood.most_follow`.** Let `D` and `Q` be closed and bounded, `D` between the sizes `α` and `β`, and let `Q` contain the box of the sizes from `α'` to `β'` and the field values up to `R₀ + (β - α)`. Then the state and its slopes in `D` are at most `L ^ 2` and `L` times the state in `Q`. With `D = Q` this bounds the momenta near a region, and with `Q` smaller than `D` it says that the state in the region is not much smaller than on the larger set. -/
theorem for_most [CompleteSpace W] {α β α' β' a₀ R₀ P v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (h₀ : a₀ ∈ Icc α β) (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (R0 : 0 ≤ R₀) :
    ∃ L K₀ : ℝ, 0 ≤ L ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Starts K a₀ R₀ P Ψ Ψ₁ Ψ₂ →
      ∀ D Q : Set (Fin (n + 1) → ℝ), IsCompact D → (∀ q ∈ D, q 0 ∈ Icc α β) → IsCompact Q → box n α' β' (R₀ + (β - α)) ⊆ Q →
        ∑ i, ∫ q in D, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ L ^ 2 * ∫ q in Q, ‖Ψ q‖ ^ 2 ∧ ∫ q in D, ‖Ψ q‖ ^ 2 ≤ L * ∫ q in Q, ‖Ψ q‖ ^ 2 := by
  obtain ⟨L, K₀, L0, K₀1, main⟩ := flow (P := P) T h₀ hα w hβ R0
  refine ⟨L + 1, K₀, by positivity, K₀1, fun K hK Ψ Ψ₁ Ψ₂ so st D Q cD inD cQ sub => ?_⟩
  obtain ⟨far, le⟩ := main K hK Ψ Ψ₁ Ψ₂ so st
  have αβ : α ≤ β := h₀.1.trans h₀.2
  have r0 : 0 ≤ R₀ + (β - α) := by linarith
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have c₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  have cn : Continuous fun q => ‖Ψ q‖ ^ 2 := cΨ.norm.pow 2
  have cm : ∀ i, Continuous fun q => ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 := fun i => ((c₁ i).const_smul _).norm.pow 2
  have cs : Continuous fun q => ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 := continuous_finset_sum _ fun i _ => cm i
  have I : ∀ {S : Set (Fin (n + 1) → ℝ)} {g : (Fin (n + 1) → ℝ) → ℝ}, IsCompact S → Continuous g → IntegrableOn g S := fun cS cg => cg.continuousOn.integrableOn_compact cS
  have zero : ∀ q ∈ D \ box n α β (R₀ + (β - α)), ‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 = 0 := fun q hq => by
    have hs := inD q hq.1
    have big : (fun x : Fin n => q x.succ) ∉ Metric.closedBall 0 (R₀ + (β - α)) := fun h => hq.2 ⟨hs, (ball_iff r0 _).mp h⟩
    have a1 : |q 0 - a₀| ≤ β - α := abs_sub_le_iff.mpr ⟨by linarith [hs.2, h₀.1], by linarith [hs.1, h₀.2]⟩
    obtain ⟨z, z₁⟩ := far q hs (lt_of_le_of_lt (add_le_add le_rfl a1) (large r0 big))
    simp [z, z₁]
  have up : ∫ q in D, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ ∫ q in box n α β (R₀ + (β - α)), (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) := by
    have cb := box_compact (n := n) α β (R₀ + (β - α))
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero cD.measurableSet inter_subset_left fun q hq => zero q ⟨hq.1, fun h => hq.2 ⟨hq.1, h⟩⟩]
    exact setIntegral_mono_set (I cb (cn.add cs)) (Filter.Eventually.of_forall fun q => by positivity) inter_subset_right.eventuallyLE
  have down : ∫ q in box n α' β' (R₀ + (β - α)), ‖Ψ q‖ ^ 2 ≤ ∫ q in Q, ‖Ψ q‖ ^ 2 := setIntegral_mono_set (I cQ cn) (Filter.Eventually.of_forall fun q => by positivity) sub.eventuallyLE
  have Q0 : 0 ≤ ∫ q in Q, ‖Ψ q‖ ^ 2 := integral_nonneg fun q => by positivity
  have all := (up.trans le).trans (mul_le_mul_of_nonneg_left down L0)
  rw [integral_add (I cD cn) (I cD cs), integral_finset_sum _ fun i _ => I cD (cm i)] at all
  have n1 : 0 ≤ ∫ q in D, ‖Ψ q‖ ^ 2 := integral_nonneg fun q => by positivity
  have n2 : 0 ≤ ∑ i, ∫ q in D, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 := Finset.sum_nonneg fun i _ => integral_nonneg fun q => by positivity
  have LQ := mul_nonneg L0 Q0
  exact ⟨by nlinarith [mul_nonneg L0 LQ], by linarith⟩
end

/-! ### Part D. The potential of relativity -/

/-- **The potential of one size and a field at `n` places,** with the constant `Λ`, the mass `μ` and the differences between places. `near x y` says how strongly the places `x` and `y` are connected. The size is `exp a`. -/
noncomputable def well (Λ μ : ℝ) (near : Fin n → Fin n → ℝ) (q : Fin (n + 1) → ℝ) : ℝ := Real.exp (6 * q 0) * (Λ + μ ^ 2 * ∑ x : Fin n, q x.succ ^ 2) + Real.exp (4 * q 0) * ∑ x : Fin n, ∑ y : Fin n, near x y * (q x.succ - q y.succ) ^ 2

/-- **This potential satisfies the conditions,** without energy of the content, for `Λ > 0`, with `C = 6`. So the conditions of `flow` can be satisfied by fields that act on each other. -/
theorem well_tame {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Λ μ : ℝ} (Λ0 : 0 < Λ) {near : Fin n → Fin n → ℝ} (pos : ∀ x y, 0 ≤ near x y) (α β : ℝ) : Tame (W := W) α β (Real.exp (6 * α) * Λ) 6 (well Λ μ near) 0 := by
  have s : ContDiff ℝ 1 (well Λ μ near) := by unfold well; fun_prop
  have A0 : ∀ q : Fin (n + 1) → ℝ, 0 ≤ μ ^ 2 * ∑ x : Fin n, q x.succ ^ 2 := fun q => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have B0 : ∀ q : Fin (n + 1) → ℝ, 0 ≤ Real.exp (4 * q 0) * ∑ x : Fin n, ∑ y : Fin n, near x y * (q x.succ - q y.succ) ^ 2 := fun q => mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (pos x y) (sq_nonneg _))
  have low : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → Real.exp (6 * α) * Λ ≤ well Λ μ near q := fun q hq => by
    have h1 : Real.exp (6 * α) * Λ ≤ Real.exp (6 * q 0) * (Λ + μ ^ 2 * ∑ x : Fin n, q x.succ ^ 2) := mul_le_mul (Real.exp_le_exp.mpr (by linarith [hq.1])) (by linarith [A0 q]) Λ0.le (Real.exp_pos _).le
    unfold well
    linarith [B0 q]
  have V0 : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → 0 ≤ well Λ μ near q := fun q hq => (by positivity : 0 ≤ Real.exp (6 * α) * Λ).trans (low q hq)
  refine ⟨by positivity, s, contDiff_const, fun q _ u w => by simp, low, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have d := along_slope s 0 (join (q 0) fun x => q x.succ)
    simp only [join_size] at d
    have e : ∀ c : ℝ, HasDerivAt (fun t : ℝ => Real.exp (c * (q 0 + t))) (Real.exp (c * (q 0 + 0)) * (c * 1)) 0 := fun c => (((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul c).exp
    have d' := ((e 6).mul_const (Λ + μ ^ 2 * ∑ x : Fin n, q x.succ ^ 2)).add ((e 4).mul_const (∑ x : Fin n, ∑ y : Fin n, near x y * (q x.succ - q y.succ) ^ 2))
    have u := d.unique d'
    rw [join_all, add_zero] at u
    have h1 : 0 ≤ Real.exp (6 * q 0) * (Λ + μ ^ 2 * ∑ x : Fin n, q x.succ ^ 2) := mul_nonneg (Real.exp_pos _).le (by linarith [A0 q])
    have h2 := B0 q
    rw [u, abs_of_nonneg (by linarith)]
    unfold well
    linarith
  · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (V0 q hq)
  · have z : fderiv ℝ (0 : (Fin (n + 1) → ℝ) → W →L[ℂ] W) q = 0 := fderiv_const_apply 0
    simpa [z] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (V0 q hq)

#print axioms box_compact
#print axioms ball_iff
#print axioms box_sum
#print axioms Tame.grow
#print axioms both_apply
#print axioms along_slope
#print axioms re_le
#print axioms re_both
#print axioms Tame.firm
#print axioms state_twice
#print axioms state_holds
#print axioms Tame.bounds
#print axioms large
#print axioms zero_far
#print axioms same_ball
#print axioms flow
#print axioms for_most
#print axioms well_tame
end Fieldflow
