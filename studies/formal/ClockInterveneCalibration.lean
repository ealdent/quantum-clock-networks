import Formal.ClockInterveneWait

/-!
A converse on a fixed, calibrated apparatus. Read the energy populations
and two within-energy interference settings per pair. These controls
distinguish all stationary input candidates. No assumption about the
remaining tests is needed to state the exact compatibility criterion.
-/
noncomputable section
namespace ClockNetwork.Intervene.Sector
open scoped ComplexConjugate
open Complex Finset Classical

variable {X R : Type} [Fintype X] {H : X → ℝ} {ρ τ : Table X}

def spot (a : X) : Table X := fun i j => if i = a ∧ j = a then 1 else 0

/-- Project onto (|a⟩ + z |b⟩)/√2 for distinct a,b and |z| = 1. -/
def fringe (a b : X) (z : ℂ) : Table X := fun i j =>
  ((if i = a then 1 else 0) + (if i = b then z else 0)) *
  conj ((if j = a then 1 else 0) + (if j = b then z else 0)) / 2

omit [Fintype X] in
theorem spot_invariant (H : X → ℝ) (a : X) : Invariant H (spot a) := by
  intro i j h
  simp only [spot, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact (h rfl).elim

omit [Fintype X] in
theorem fringe_invariant {a b : X} (e : H a = H b) (z : ℂ) :
    Invariant H (fringe a b z) := by
  intro i j h
  by_cases p : H i = H a
  · have x : j ≠ a := fun w => h (w.symm ▸ p)
    have y : j ≠ b := fun w => h (by rw [w, p, e])
    simp [fringe,x,y]
  have x : i ≠ a := fun w => p (by rw [w])
  have y : i ≠ b := fun w => p (by rw [w,e])
  simp [fringe,x,y]

theorem spot_read (ρ : Table X) (a : X) : weight ρ (spot a) = ρ a a := by
  simp [weight, spot, ite_and]

theorem fringe_read (ρ : Table X) (a b : X) (z : ℂ) :
    weight ρ (fringe a b z) =
      (ρ a a + z * ρ a b + conj z * ρ b a + z * conj z * ρ b b)/2 := by
  have one (i : X) : ∑ j, ρ i j * ((if j = a then 1 else 0) + (if j = b then z else 0)) =
      ρ i a + ρ i b * z := by simp [mul_add, mul_ite, sum_add_distrib]
  unfold weight fringe
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← sum_mul, one]
  simp [mul_add, map_add, mul_ite, sum_add_distrib, apply_ite (⇑(conj : ℂ →+* ℂ))]
  ring

/-- The only required calibration settings, taken on identically prepared
samples. No measurement of coherences between distinct energies. -/
structure Calibrated (H : X → ℝ) (ρ τ : Table X) : Prop where
  single : ∀ a, weight ρ (spot a) = weight τ (spot a)
  pair : ∀ a b, a ≠ b → H a = H b → ∀ z : ℂ, z = 1 ∨ z = I →
    weight ρ (fringe a b z) = weight τ (fringe a b z)

theorem cut_passes (H : X → ℝ) (ρ : Table X) : Calibrated H ρ (cut H ρ) := by
  refine ⟨fun a => (invariant_read (spot_invariant H a) ρ).symm, ?_⟩
  intro a b _ e z _
  exact (invariant_read (fringe_invariant e z) ρ).symm

theorem unique_candidate (h : Calibrated H ρ τ) (f : Invariant H τ) :
    τ = cut H ρ := by
  have d (i : X) : ρ i i = τ i i := by simpa only [spot_read] using h.single i
  funext a b
  by_cases e : H a = H b
  · rw [cut, if_pos e]
    by_cases s : a = b
    · rw [s,d]
    have u := h.pair a b s e 1 (Or.inl rfl)
    have v := h.pair a b s e I (Or.inr rfl)
    rw [fringe_read, fringe_read, d a, d b, map_one] at u
    rw [fringe_read, fringe_read, d a, d b, conj_I] at v
    have w : I * (τ a b - ρ a b) = 0 := by linear_combination -I*u - v
    exact sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left I_ne_zero)
  simp [cut,e,f a b e]

/-- The additional observations may include arbitrary interventions.
An exact exclusion test with no search over density matrices left. -/
theorem stationary_iff (H : X → ℝ) (ρ : Table X) (s : State ρ)
    (allowed : Table X → Prop) (data : Table X → R) :
    (∃ τ, State τ ∧ allowed τ ∧ Invariant H τ ∧ Calibrated H ρ τ ∧ data τ = data ρ) ↔
      allowed (cut H ρ) ∧ data (cut H ρ) = data ρ := by
  constructor
  · rintro ⟨τ,_,a,f,c,h⟩
    rw [← unique_candidate c f]
    exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact ⟨_,cut_state H s,a,fixed H ρ,cut_passes H ρ,h⟩

end ClockNetwork.Intervene.Sector
