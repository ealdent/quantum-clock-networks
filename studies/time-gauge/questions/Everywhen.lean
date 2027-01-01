import Space
import Mathlib.Algebra.Order.Group.Lattice

/- Flat spacetime out of bare questions. A question can be asked at every place and time of a flat spacetime. Take all these questions as a bare set, with nothing that says when or where. If the energy has a lowest value for the directions inside the forward light cone, and only for these, then the set fixes the number of dimensions, the light cones, and which side of them is the future. -/
namespace Everywhen
open Space Straight
open scoped InnerProductSpace

section cones
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The forward light cone, with the light speed one: what can be reached from here and now. -/
def Ahead (v : ℝ × E) : Prop := ‖v.2‖ ≤ v.1

/-- The square of the interval. -/
def interval (v : ℝ × E) : ℝ := v.1 ^ 2 - ‖v.2‖ ^ 2

omit [InnerProductSpace ℝ E] in
theorem interval_nonneg {v : ℝ × E} (h : Ahead v) : 0 ≤ interval v := by
  have : ‖v.2‖ ≤ v.1 := h
  have := norm_nonneg v.2
  unfold interval; nlinarith

/-- What is strictly inside the cone stays inside after a small change. -/
theorem room {v : ℝ × E} (h : Ahead v) (i : 0 < interval v) (w : ℝ × E) : ∃ ε : ℝ, 0 < ε ∧ Ahead (v - ε • w) := by
  have h : ‖v.2‖ ≤ v.1 := h
  have i : 0 < v.1 ^ 2 - ‖v.2‖ ^ 2 := i
  have n := norm_nonneg v.2
  have lt : ‖v.2‖ < v.1 := lt_of_le_of_ne h fun e => by rw [e, sub_self] at i; exact lt_irrefl _ i
  have m := norm_nonneg w.2
  have p : 0 < |w.1| + ‖w.2‖ + 1 := by positivity
  refine ⟨(v.1 - ‖v.2‖) / (|w.1| + ‖w.2‖ + 1), div_pos (sub_pos.mpr lt) p, ?_⟩
  set ε := (v.1 - ‖v.2‖) / (|w.1| + ‖w.2‖ + 1) with hε
  have ε0 : 0 < ε := div_pos (sub_pos.mpr lt) p
  have e : ε * (|w.1| + ‖w.2‖ + 1) = v.1 - ‖v.2‖ := div_mul_cancel₀ _ p.ne'
  show ‖v.2 - ε • w.2‖ ≤ v.1 - ε * w.1
  have a := norm_sub_le v.2 (ε • w.2)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ε0] at a
  nlinarith [le_abs_self w.1]

/-- **A linear change that keeps the forward light cone keeps the interval**, up to one factor for all of spacetime. -/
theorem cone (S : (ℝ × E) ≃ₗ[ℝ] ℝ × F) (h : ∀ v, Ahead v ↔ Ahead (S v)) : ∃ c : ℝ, 0 < c ∧ ∀ v, interval (S v) = c * interval v := by
  set o : ℝ × E := (1, 0) with ho
  have ao : Ahead o := by show ‖(0 : E)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  -- Light goes to light.
  have light : ∀ u : E, ‖u‖ = 1 → interval (S (1, u)) = 0 := fun u hu => by
    have a : Ahead ((1, u) : ℝ × E) := by show ‖u‖ ≤ 1; exact hu.le
    refine le_antisymm ?_ (interval_nonneg ((h _).mp a))
    by_contra no
    push_neg at no
    obtain ⟨ε, ε0, hε⟩ := room ((h _).mp a) no (S o)
    rw [← map_smul, ← map_sub, ← h] at hε
    have : ‖u - ε • (0 : E)‖ ≤ 1 - ε * 1 := hε
    rw [smul_zero, sub_zero, hu] at this
    linarith
  -- The interval after the change, as a function of time and place.
  have sp : ∀ (t : ℝ) (x : E), S (t, x) = t • S o + S (0, x) := fun t x => by rw [← map_smul, ← map_add]; congr 1; ext <;> simp [ho]
  let q (v w : ℝ × F) : ℝ := v.1 * w.1 - ⟪v.2, w.2⟫_ℝ
  have qq : ∀ v : ℝ × F, interval v = q v v := fun v => by show v.1 ^ 2 - ‖v.2‖ ^ 2 = v.1 * v.1 - ⟪v.2, v.2⟫_ℝ; rw [real_inner_self_eq_norm_sq]; ring
  have exp : ∀ (t : ℝ) (x : E), interval (S (t, x)) = t ^ 2 * interval (S o) + 2 * t * q (S o) (S (0, x)) + interval (S (0, x)) := fun t x => by
    rw [sp, qq, qq, qq]
    show (t * (S o).1 + (S (0, x)).1) * (t * (S o).1 + (S (0, x)).1) - ⟪t • (S o).2 + (S (0, x)).2, t • (S o).2 + (S (0, x)).2⟫_ℝ = _
    rw [inner_add_add_self, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, real_inner_comm (S o).2 (S (0, x)).2]
    show _ = t ^ 2 * ((S o).1 * (S o).1 - ⟪(S o).2, (S o).2⟫_ℝ) + 2 * t * ((S o).1 * (S (0, x)).1 - ⟪(S o).2, (S (0, x)).2⟫_ℝ) + ((S (0, x)).1 * (S (0, x)).1 - ⟪(S (0, x)).2, (S (0, x)).2⟫_ℝ)
    simp only [conj_trivial]; ring
  have unit : ∀ u : E, ‖u‖ = 1 → q (S o) (S (0, u)) = 0 ∧ interval (S (0, u)) = -interval (S o) := fun u hu => by
    have a := light u hu
    have b := light (-u) (by rwa [norm_neg])
    have neg : S (0, -u) = -S (0, u) := by rw [← map_neg]; congr 1; ext <;> simp
    rw [exp] at a b
    have n1 : q (S o) (S (0, -u)) = -q (S o) (S (0, u)) := by rw [neg]; show (S o).1 * -(S (0, u)).1 - ⟪(S o).2, -(S (0, u)).2⟫_ℝ = -((S o).1 * (S (0, u)).1 - ⟪(S o).2, (S (0, u)).2⟫_ℝ); rw [inner_neg_right]; ring
    have n2 : interval (S (0, -u)) = interval (S (0, u)) := by rw [neg]; show (-(S (0, u)).1) ^ 2 - ‖-(S (0, u)).2‖ ^ 2 = _; rw [norm_neg, neg_sq]; rfl
    rw [n1, n2] at b
    constructor <;> linarith
  have all : ∀ v : ℝ × E, interval (S v) = interval (S o) * interval v := fun ⟨t, x⟩ => by
    rw [exp]
    show _ = interval (S o) * (t ^ 2 - ‖x‖ ^ 2)
    rcases eq_or_ne x 0 with rfl | x0
    · have : S ((0, 0) : ℝ × E) = 0 := map_zero S
      rw [this]
      show t ^ 2 * interval (S o) + 2 * t * ((S o).1 * 0 - ⟪(S o).2, 0⟫_ℝ) + (0 ^ 2 - ‖(0 : F)‖ ^ 2) = _
      rw [inner_zero_right, norm_zero, norm_zero]; ring
    · have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr x0
      obtain ⟨a, b⟩ := unit (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0])
      have e : S (0, x) = ‖x‖ • S (0, ‖x‖⁻¹ • x) := by rw [← map_smul]; congr 1; ext <;> simp [n0]
      have e1 : q (S o) (S (0, x)) = ‖x‖ * q (S o) (S (0, ‖x‖⁻¹ • x)) := by rw [e]; show (S o).1 * (‖x‖ * _) - ⟪(S o).2, ‖x‖ • _⟫_ℝ = ‖x‖ * (_ - _); rw [inner_smul_right]; ring
      have e2 : interval (S (0, x)) = ‖x‖ ^ 2 * interval (S (0, ‖x‖⁻¹ • x)) := by rw [e]; show (‖x‖ * _) ^ 2 - ‖‖x‖ • _‖ ^ 2 = ‖x‖ ^ 2 * (_ - _); rw [norm_smul, norm_norm]; ring
      rw [e1, e2, a, b]; ring
  refine ⟨interval (S o), lt_of_le_of_ne (interval_nonneg ((h o).mp ao)) fun z => ?_, all⟩
  -- If the factor were zero, everything would be light.
  have r : interval (S (S.symm ((1, 0) : ℝ × F))) = 0 := by rw [all, ← z, zero_mul]
  rw [S.apply_symm_apply] at r
  have : (1 : ℝ) ^ 2 - ‖(0 : F)‖ ^ 2 = 0 := r
  rw [norm_zero] at this
  norm_num at this

end cones

section questions
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {R Q N M : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup M] [NormedSpace ℝ M] {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
variable {E : R → Q → J →L[ℂ] J} {D : R → R → ℝ} {t : R → N} {t' : R → M} {V : N → J →ₗᵢ[ℂ] J} {V' : M → J →ₗᵢ[ℂ] J} {f : N ≃ₗ[ℝ] ℝ × A} {g : M ≃ₗ[ℝ] ℝ × B}

/-- **An account of the bare questions by a flat spacetime** with the space `A`. On the occasion `r` the questions are asked at the event `f (t r)`, and there is one occasion for every event. The energy has a lowest value for the directions of the forward light cone, and only for these. This is how it is in special relativity for one particle with a mass, and for a quantum field with a vacuum, if there is anything but the vacuum. -/
structure Flat (E : R → Q → J →L[ℂ] J) (D : R → R → ℝ) (f : N ≃ₗ[ℝ] ℝ × A) (t : R → N) (V : N → J →ₗᵢ[ℂ] J) : Prop where
  times : Times E D t V
  ground : ∀ n, Floor (fun s => V (s • n)) ↔ Ahead (f n)

/-- **Flat spacetime comes out of the bare questions.** Let nothing but a number leave all the questions as they are. If two flat spacetimes both fit the bare set, then they are the same one: the events of the one go to the events of the other by a shift and a linear map that keeps the interval up to one factor, and that keeps the future. The factor is the choice of the unit. The linear map without the factor is a Lorentz transformation. -/
theorem emerges [Nontrivial J] (whole : Whole E) (a : Flat E D f t V) (a' : Flat E D g t' V') :
    ∃ (b : ℝ × B) (S : (ℝ × A) ≃ₗ[ℝ] ℝ × B) (c : ℝ), 0 < c ∧ (∀ r, g (t' r) = b + S (f (t r))) ∧ (∀ v, interval (S v) = c * interval v) ∧ ∀ v, Ahead v ↔ Ahead (S v) := by
  obtain ⟨b, S, hS⟩ := one_time a.times.fits a'.times.fits
  have back : ∀ r, t r = S.symm (-b) + S.symm (t' r) := fun r => by rw [hS, map_add, S.symm_apply_apply, map_neg]; abel
  let T : (ℝ × A) ≃ₗ[ℝ] ℝ × B := (f.symm.trans S.toLinearEquiv).trans g
  have order : ∀ v, Ahead v ↔ Ahead (T v) := fun v => by
    show Ahead v ↔ Ahead (g (S (f.symm v)))
    rw [← a'.ground]
    have := a.ground (f.symm v)
    rw [f.apply_symm_apply] at this
    rw [← this]
    refine ⟨fun l => same_ground whole a.times a'.times hS _ l, fun l => ?_⟩
    have := same_ground whole a'.times a.times back (S (f.symm v)) l
    rwa [S.symm_apply_apply] at this
  obtain ⟨c, c0, hc⟩ := cone T order
  exact ⟨g b, T, c, c0, fun r => by rw [hS, map_add]; show g b + g (S (t r)) = g b + g (S (f.symm (f (t r)))); rw [f.symm_apply_apply], hc, order⟩

/-- **The number of dimensions comes out.** -/
theorem dimension [Nontrivial J] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (whole : Whole E) (a : Flat E D f t V) (a' : Flat E D g t' V') : Module.finrank ℝ A = Module.finrank ℝ B := by
  obtain ⟨_, S, _⟩ := emerges whole a a'
  have := S.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod] at this
  omega

/-- In a flat spacetime with at least two dimensions of space two directions need not have a smallest one above both. -/
theorem apart (two : ∃ u w : A, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0) : ¬∃ least : ℝ × A → ℝ × A → ℝ × A, ∀ v w z, (Ahead (z - v) ∧ Ahead (z - w)) ↔ Ahead (z - least v w) := by
  rintro ⟨least, h⟩
  obtain ⟨u, w, hu, hw, uw⟩ := two
  set m := least (0, u) (0, -u) with hm
  -- The smallest one is straight above the middle.
  have m1 : ‖m.2 - u‖ ≤ m.1 - 0 ∧ ‖m.2 - -u‖ ≤ m.1 - 0 := (h (0, u) (0, -u) m).mpr (by rw [← hm, sub_self]; show ‖(0 : A)‖ ≤ 0; rw [norm_zero])
  have m2 : ‖(0 : A) - m.2‖ ≤ 1 - m.1 := (h (0, u) (0, -u) (1, 0)).mp ⟨by show ‖(0 : A) - u‖ ≤ 1 - 0; rw [zero_sub, norm_neg, hu, sub_zero], by show ‖(0 : A) - -u‖ ≤ 1 - 0; rw [zero_sub, neg_neg, hu, sub_zero]⟩
  have tri := norm_sub_le (m.2 - -u) (m.2 - u)
  rw [show m.2 - -u - (m.2 - u) = (2 : ℝ) • u by rw [two_smul]; abel, norm_smul, hu] at tri
  norm_num at tri
  have m0 := norm_nonneg ((0 : A) - m.2)
  have t1 : m.1 = 1 := by
    have same : ‖m.2 - -u‖ = ‖m.2 + u‖ := by rw [sub_neg_eq_add]
    linarith [m1.1, m1.2]
  have x0 : m.2 = 0 := by rw [t1, sub_self] at m2; have := norm_le_zero_iff.mp m2; rwa [zero_sub, neg_eq_zero] at this
  -- An event farther to the side is above both, but not above the smallest one.
  have side : ∀ v : A, (v = u ∨ v = -u) → ‖(3 / 4 : ℝ) • w - v‖ = 5 / 4 := fun v hv => by
    have : ‖(3 / 4 : ℝ) • w - v‖ ^ 2 = (5 / 4) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hw, inner_smul_left]
      rcases hv with rfl | rfl
      · rw [hu, real_inner_comm, uw]; norm_num
      · rw [norm_neg, hu, inner_neg_right, real_inner_comm, uw]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp this
  have := (h (0, u) (0, -u) (5 / 4, (3 / 4 : ℝ) • w)).mp ⟨by show ‖(3 / 4 : ℝ) • w - u‖ ≤ 5 / 4 - 0; rw [side u (Or.inl rfl)]; norm_num, by show ‖(3 / 4 : ℝ) • w - -u‖ ≤ 5 / 4 - 0; rw [side (-u) (Or.inr rfl)]; norm_num⟩
  have : ‖(3 / 4 : ℝ) • w - m.2‖ ≤ 5 / 4 - m.1 := this
  rw [t1, x0, sub_zero, norm_smul, hw] at this
  norm_num at this

/-- **One flat spacetime, or a time of its own for every place.** No bare set of questions fits both a flat spacetime with two or more dimensions of space and an account in which any two directions of time have a smallest one above both, as they have if the clocks at different places go on independently of each other. So the bare set decides which of the two it is. -/
theorem either [Nontrivial J] [Lattice M] [IsOrderedAddMonoid M] (whole : Whole E) (two : ∃ u w : A, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0) (a : Flat E D f t V) (a' : Times E D t' V') : ¬∀ n, Floor (fun s => V' (s • n)) ↔ 0 ≤ n := fun ground' => by
  obtain ⟨b, S, hS⟩ := one_time a.times.fits a'.fits
  have back : ∀ r, t r = S.symm (-b) + S.symm (t' r) := fun r => by rw [hS, map_add, S.symm_apply_apply, map_neg]; abel
  have order : ∀ n, Ahead (f n) ↔ 0 ≤ S n := fun n => by
    rw [← a.ground, ← ground']
    refine ⟨fun l => same_ground whole a.times a' hS _ l, fun l => ?_⟩
    have := same_ground whole a' a.times back (S n) l
    rwa [S.symm_apply_apply] at this
  refine apart two ⟨fun v w => f (S.symm (S (f.symm v) ⊔ S (f.symm w))), fun v w z => ?_⟩
  have e : ∀ v z : ℝ × A, Ahead (z - v) ↔ S (f.symm v) ≤ S (f.symm z) := fun v z => by
    rw [← sub_nonneg, ← map_sub, ← map_sub, ← order, f.apply_symm_apply]
  rw [e, e, e, f.symm_apply_apply, S.apply_symm_apply, sup_le_iff]

end questions

#print axioms cone
#print axioms emerges
#print axioms dimension
#print axioms apart
#print axioms either
end Everywhen
