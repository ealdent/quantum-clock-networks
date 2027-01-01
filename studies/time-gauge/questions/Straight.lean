import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/- The same as `Pace`, for a time with many directions. The time may be a different number at every place of space, and then the times are functions on space. The differences of the questions fix these times too, up to a change that keeps straight lines straight. -/
namespace Straight

variable {R N M : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The times `t` fit the differences `p`. For short times the difference of two questions is as large as the time between them, and only for short times is it small. The length of a time says how fast the questions change in this direction. -/
structure Fits (p : R → R → ℝ) (t : R → N) : Prop where
  bij : Function.Bijective t
  first : ∀ ε > 0, ∃ δ > 0, ∀ a b, ‖t a - t b‖ < δ → |p a b - ‖t a - t b‖| ≤ ε * ‖t a - t b‖
  small : ∀ ε > 0, ∃ δ > 0, ∀ a b, p a b < δ → ‖t a - t b‖ < ε

omit [NormedSpace ℝ N] [NormedSpace ℝ M] in
/-- Short steps of the one time are hardly longer in the other. -/
theorem steps {p : R → R → ℝ} {t : R → N} {t' : R → M} (h : Fits p t) (h' : Fits p t') {ε : ℝ} (e0 : 0 < ε) : ∃ δ > 0, ∀ a b, ‖t a - t b‖ < δ → ‖t' a - t' b‖ ≤ (1 + ε) * ‖t a - t b‖ := by
  let η := min (1 / 2) (ε / (4 + 2 * ε))
  have η0 : 0 < η := lt_min (by norm_num) (by positivity)
  have η1 : η ≤ 1 / 2 := min_le_left _ _
  have η2 : η * (4 + 2 * ε) ≤ ε := by have := min_le_right (1 / 2) (ε / (4 + 2 * ε)); rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨δ₁, d₁, f₁⟩ := h.first η η0
  obtain ⟨δ₂, d₂, f₂⟩ := h'.first η η0
  obtain ⟨δ₃, d₃, f₃⟩ := h'.small δ₂ d₂
  refine ⟨min δ₁ (δ₃ / 2), lt_min d₁ (by positivity), fun a b l => ?_⟩
  have x0 := norm_nonneg (t a - t b)
  have a₁ := (abs_le.mp (f₁ a b (l.trans_le (min_le_left _ _)))).2
  have l' := l.trans_le (min_le_right _ _)
  have a₂ := (abs_le.mp (f₂ a b (f₃ a b (by nlinarith)))).1
  -- `(1 - η) y ≤ (1 + η) x`
  have y : (1 - η) * ‖t' a - t' b‖ ≤ (1 + η) * ‖t a - t b‖ := by linarith
  have c : 1 + η ≤ (1 - η) * (1 + ε) := by nlinarith
  have : (1 - η) * ‖t' a - t' b‖ ≤ (1 - η) * ((1 + ε) * ‖t a - t b‖) := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

omit [NormedSpace ℝ M] in
/-- Then a long way is not longer in the other time either. -/
theorem shorter {φ : N → M} (st : ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ → ‖φ x - φ y‖ ≤ (1 + ε) * ‖x - y‖) (x y : N) : ‖φ x - φ y‖ ≤ ‖x - y‖ := by
  refine le_of_forall_pos_le_add fun η η0 => ?_
  have e0 : 0 < η / (‖x - y‖ + 1) := by positivity
  obtain ⟨δ, d, f⟩ := st _ e0
  obtain ⟨m, hm⟩ := exists_nat_gt (‖x - y‖ / δ)
  have m0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  -- The way in `m` equal steps.
  let z : ℕ → N := fun j => y + ((j : ℝ) / m) • (x - y)
  have step : ∀ j, ‖z (j + 1) - z j‖ = ‖x - y‖ / m := fun j => by
    have : z (j + 1) - z j = ((1 : ℝ) / m) • (x - y) := by
      show y + (((j + 1 : ℕ) : ℝ) / m) • (x - y) - (y + ((j : ℝ) / m) • (x - y)) = _
      push_cast; rw [add_div]; module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
  have all : ∀ j, ‖φ (z j) - φ (z 0)‖ ≤ j * ((1 + η / (‖x - y‖ + 1)) * (‖x - y‖ / m)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have s := f (z (j + 1)) (z j) (by rw [step, div_lt_iff₀ m0]; rwa [div_lt_iff₀ d, mul_comm] at hm)
      rw [step] at s
      have := norm_add_le (φ (z (j + 1)) - φ (z j)) (φ (z j) - φ (z 0))
      rw [sub_add_sub_cancel] at this
      push_cast; linarith
  have e := all m
  have z0 : z 0 = y := by show y + (((0 : ℕ) : ℝ) / m) • (x - y) = y; simp
  have zm : z m = x := by show y + ((m : ℝ) / m) • (x - y) = x; rw [div_self m0.ne', one_smul]; abel
  rw [z0, zm] at e
  have s : (m : ℝ) * ((1 + η / (‖x - y‖ + 1)) * (‖x - y‖ / m)) = ‖x - y‖ + η * (‖x - y‖ / (‖x - y‖ + 1)) := by field_simp
  rw [s] at e
  have : ‖x - y‖ / (‖x - y‖ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  nlinarith

/-- A map onto that keeps all distances. -/
structure Keeps (φ : N → M) : Prop where
  onto : Function.Surjective φ
  dist : ∀ x y, ‖φ x - φ y‖ = ‖x - y‖

omit [NormedSpace ℝ N] [NormedSpace ℝ M] in
theorem Keeps.inj {φ : N → M} (h : Keeps φ) : Function.Injective φ := fun x y e => by
  have := h.dist x y
  rw [e, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)

/-- What keeps all distances and leaves `a` and `b` where they are leaves the place halfway between them where it is. This is the argument of Mazur and Ulam in the form of Väisälä. -/
theorem halfway {a b : N} {φ : N → N} (h : Keeps φ) (ha : φ a = a) (hb : φ b = b) : φ ((1 / 2 : ℝ) • (a + b)) = (1 / 2 : ℝ) • (a + b) := by
  set z := (1 / 2 : ℝ) • (a + b) with hz
  let T : Set ℝ := {r | ∃ φ : N → N, Keeps φ ∧ φ a = a ∧ φ b = b ∧ r = ‖φ z - z‖}
  have up : BddAbove T := ⟨2 * ‖z - a‖, by
    rintro _ ⟨φ, h, ha, -, rfl⟩
    have := norm_sub_le (φ z - φ a) (z - a)
    rw [h.dist, ha, sub_sub_sub_cancel_right] at this
    linarith⟩
  have twice : ∀ r ∈ T, 2 * r ∈ T := by
    rintro _ ⟨φ, h, ha, hb, rfl⟩
    let e := Equiv.ofBijective φ ⟨h.inj, h.onto⟩
    have ee : ∀ x, φ (e.symm x) = x := fun x => e.apply_symm_apply x
    have es : ∀ x, e.symm (φ x) = x := fun x => e.symm_apply_apply x
    have ed : ∀ x y, ‖e.symm x - e.symm y‖ = ‖x - y‖ := fun x y => by rw [← h.dist, ee, ee]
    -- The reflection at `z`.
    let ρ : N → N := fun x => (2 : ℝ) • z - x
    have ρρ : ∀ x, ρ (ρ x) = x := fun x => by show (2 : ℝ) • z - ((2 : ℝ) • z - x) = x; abel
    have ρd : ∀ x y, ‖ρ x - ρ y‖ = ‖x - y‖ := fun x y => by rw [show ρ x - ρ y = -(x - y) by show (2 : ℝ) • z - x - ((2 : ℝ) • z - y) = _; abel, norm_neg]
    have z2 : (2 : ℝ) • z = a + b := by rw [hz, smul_smul]; norm_num
    have ρa : ρ a = b := by show (2 : ℝ) • z - a = b; rw [z2]; abel
    have ρb : ρ b = a := by show (2 : ℝ) • z - b = a; rw [z2]; abel
    have ρz : ρ z = z := by show (2 : ℝ) • z - z = z; module
    refine ⟨fun x => ρ (e.symm (ρ (φ x))), ⟨fun y => ⟨e.symm (ρ (φ (ρ y))), ?_⟩, fun x y => by rw [ρd, ed, ρd, h.dist]⟩, ?_, ?_, ?_⟩
    · show ρ (e.symm (ρ (φ (e.symm (ρ (φ (ρ y))))))) = y
      rw [ee, ρρ, es, ρρ]
    · show ρ (e.symm (ρ (φ a))) = a
      rw [ha, ρa, show e.symm b = b by rw [← hb, es, hb], ρb]
    · show ρ (e.symm (ρ (φ b))) = b
      rw [hb, ρb, show e.symm a = a by rw [← ha, es, ha], ρa]
    · show 2 * ‖φ z - z‖ = ‖ρ (e.symm (ρ (φ z))) - z‖
      calc 2 * ‖φ z - z‖ = ‖(2 : ℝ) • (φ z - z)‖ := by rw [norm_smul]; norm_num
        _ = ‖φ z - ρ (φ z)‖ := by congr 1; show _ = φ z - ((2 : ℝ) • z - φ z); module
        _ = ‖ρ (φ z) - φ z‖ := norm_sub_rev _ _
        _ = ‖e.symm (ρ (φ z)) - z‖ := by rw [← h.dist (e.symm _) z, ee]
        _ = ‖ρ (e.symm (ρ (φ z))) - ρ z‖ := (ρd _ _).symm
        _ = _ := by rw [ρz]
  have hT : ‖φ z - z‖ ∈ T := ⟨φ, h, ha, hb, rfl⟩
  have l : sSup T ≤ 0 := by
    have : ∀ r ∈ T, r ≤ sSup T / 2 := fun r hr => by have := le_csSup up (twice r hr); linarith
    have := csSup_le ⟨_, hT⟩ this
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((le_csSup up hT).trans l))

/-- **What keeps all distances keeps straight lines** (Mazur and Ulam 1932). -/
theorem line {φ : N → M} (h : Keeps φ) : ∃ S : N ≃ₗᵢ[ℝ] M, ∀ x, φ x = φ 0 + S x := by
  have half : ∀ a b, φ ((1 / 2 : ℝ) • (a + b)) = (1 / 2 : ℝ) • (φ a + φ b) := fun a b => by
    let e := Equiv.ofBijective φ ⟨h.inj, h.onto⟩
    have ee : ∀ x, φ (e.symm x) = x := fun x => e.apply_symm_apply x
    have es : ∀ x, e.symm (φ x) = x := fun x => e.symm_apply_apply x
    have ed : ∀ x y, ‖e.symm x - e.symm y‖ = ‖x - y‖ := fun x y => by rw [← h.dist, ee, ee]
    let χ : N → N := fun x => a + b - e.symm (φ a + φ b - φ x)
    have k : Keeps χ := ⟨fun y => ⟨e.symm (φ a + φ b - φ (a + b - y)), by
      show a + b - e.symm (φ a + φ b - φ (e.symm (φ a + φ b - φ (a + b - y)))) = y
      rw [ee, sub_sub_cancel, es, sub_sub_cancel]⟩, fun x y => by
      show ‖a + b - e.symm (φ a + φ b - φ x) - (a + b - e.symm (φ a + φ b - φ y))‖ = _
      rw [sub_sub_sub_cancel_left, ed, sub_sub_sub_cancel_left, h.dist]⟩
    have := halfway k (a := a) (b := b) (by show a + b - e.symm (φ a + φ b - φ a) = a; rw [add_sub_cancel_left, es, add_sub_cancel_right])
      (by show a + b - e.symm (φ a + φ b - φ b) = b; rw [add_sub_cancel_right, es, add_sub_cancel_left])
    have q : e.symm (φ a + φ b - φ ((1 / 2 : ℝ) • (a + b))) = (1 / 2 : ℝ) • (a + b) := by
      have : a + b - e.symm (φ a + φ b - φ ((1 / 2 : ℝ) • (a + b))) = (1 / 2 : ℝ) • (a + b) := this
      rw [sub_eq_iff_eq_add] at this
      have two : a + b = (1 / 2 : ℝ) • (a + b) + (1 / 2 : ℝ) • (a + b) := by module
      exact (add_left_cancel (two.symm.trans this)).symm
    have := congrArg φ q
    rw [ee, sub_eq_iff_eq_add] at this
    rw [this]; module
  let ψ : N → M := fun x => φ x - φ 0
  have ψ0 : ψ 0 = 0 := sub_self _
  have ψh : ∀ a b, ψ ((1 / 2 : ℝ) • (a + b)) = (1 / 2 : ℝ) • (ψ a + ψ b) := fun a b => by show φ _ - φ 0 = (1 / 2 : ℝ) • (φ a - φ 0 + (φ b - φ 0)); rw [half]; module
  have ψ2 : ∀ a, ψ ((2 : ℝ) • a) = (2 : ℝ) • ψ a := fun a => by
    have := ψh ((2 : ℝ) • a) 0
    rw [ψ0, add_zero, add_zero, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
    rw [this, smul_smul]; norm_num
  have add : ∀ a b, ψ (a + b) = ψ a + ψ b := fun a b => by
    have := ψh ((2 : ℝ) • a) ((2 : ℝ) • b)
    rw [ψ2, ψ2, ← smul_add, ← smul_add, smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul] at this
    exact this
  have nor : ∀ a b, ‖ψ a - ψ b‖ = ‖a - b‖ := fun a b => by show ‖φ a - φ 0 - (φ b - φ 0)‖ = _; rw [sub_sub_sub_cancel_right, h.dist]
  have cont : Continuous ψ := (Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, nor]).continuous
  let A : N →+ M := ⟨⟨ψ, ψ0⟩, add⟩
  let L := A.toRealLinearMap cont
  let L' : N →ₗᵢ[ℝ] M := ⟨L.toLinearMap, fun x => by have := nor x 0; rwa [ψ0, sub_zero, sub_zero] at this⟩
  refine ⟨LinearIsometryEquiv.ofSurjective L' fun y => ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := h.onto (y + φ 0)
    exact ⟨x, by show φ x - φ 0 = y; rw [hx, add_sub_cancel_right]⟩
  · show φ x = φ 0 + (φ x - φ 0); abel

/-- **The questions fix the times, also with many directions of time.** If two assignments of times both fit the differences of the questions, they differ by the choice of the zero point and by a linear map that keeps all lengths. -/
theorem one_time {p : R → R → ℝ} {t : R → N} {t' : R → M} (h : Fits p t) (h' : Fits p t') : ∃ (b : M) (S : N ≃ₗᵢ[ℝ] M), ∀ r, t' r = b + S (t r) := by
  let e := Equiv.ofBijective t h.bij
  let e' := Equiv.ofBijective t' h'.bij
  have te : ∀ x, t (e.symm x) = x := fun x => e.apply_symm_apply x
  have te' : ∀ x, t' (e'.symm x) = x := fun x => e'.apply_symm_apply x
  have et : ∀ r, e.symm (t r) = r := fun r => e.symm_apply_apply r
  have et' : ∀ r, e'.symm (t' r) = r := fun r => e'.symm_apply_apply r
  have one := shorter (φ := fun x => t' (e.symm x)) fun ε e0 => by
    obtain ⟨δ, d, f⟩ := steps h h' e0
    exact ⟨δ, d, fun x y l => by have := f (e.symm x) (e.symm y) (by rwa [te, te]); rwa [te, te] at this⟩
  have two := shorter (φ := fun x => t (e'.symm x)) fun ε e0 => by
    obtain ⟨δ, d, f⟩ := steps h' h e0
    exact ⟨δ, d, fun x y l => by have := f (e'.symm x) (e'.symm y) (by rwa [te', te']); rwa [te', te'] at this⟩
  obtain ⟨S, hS⟩ := line (φ := fun x => t' (e.symm x)) ⟨fun y => ⟨t (e'.symm y), by show t' (e.symm (t (e'.symm y))) = y; rw [et, te']⟩, fun x y => le_antisymm (one x y) (by
    have := two (t' (e.symm x)) (t' (e.symm y))
    simpa only [et', te] using this)⟩
  exact ⟨_, S, fun r => by have := hS (t r); simpa only [et] using this⟩

#print axioms halfway
#print axioms line
#print axioms one_time
end Straight
