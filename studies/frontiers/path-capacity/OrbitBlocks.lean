import Frontiers.path_capacity.extensions.EnergySupport

/-! In a stationary mean the date law must erase each occupied gap. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} (C : Clock d)

/-- In this basis stationarity retains every block of equal energy. -/
def quiet (R : CMat (Fin d)) : Prop := ∀ i j, C.energy i ≠ C.energy j → R i j = 0

def H := Matrix.diagonal fun i => (C.energy i : ℂ)

theorem quiet_iff (R : CMat (Fin d)) : C.quiet R ↔ C.H * R = R * C.H := by
  unfold H
  constructor
  · intro h
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases e : C.energy i = C.energy j
    · rw [e,mul_comm]
    rw [h i j e,mul_zero,zero_mul]
  intro h i j e
  have k := congr_arg (fun M => M i j) h
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at k
  have u : (C.energy i:ℂ) ≠ C.energy j := by exact_mod_cast e
  exact (mul_eq_zero.mp (show ((C.energy i:ℂ)-C.energy j)*R i j = 0 by
    rw [sub_mul,k,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr u)

theorem cell (t : Interval) (i j : Fin d) : C.source.state t i j =
    ((√(C.p i):ℂ) * (√(C.p j):ℂ)) * wave ((C.energy i - C.energy j) * t.val) := by
  simp only [source,ray_entry,Function.comp_apply,vector,star_mul',Complex.star_def,
    Complex.conj_ofReal,sub_mul,← wave_difference]
  ring

variable (μ : Measure Interval)

theorem average_cell (i j : Fin d) : C.source.average μ i j =
    ((√(C.p i):ℂ) * (√(C.p j):ℂ)) *
      ∫ t : Interval, wave ((C.energy i - C.energy j) * t.val) ∂μ := by
  simp only [Source.average,Matrix.of_apply,C.cell,integral_const_mul]

theorem phase_cancel (h : C.quiet (C.source.average μ))
    {a b : ℝ} (ha : a ∈ C.active) (hb : b ∈ C.active) (ab : a ≠ b) :
    (∫ t : Interval, wave ((a-b) * t.val) ∂μ) = 0 := by
  obtain ⟨i,u,p⟩ := C.represents ⟨a,ha⟩
  obtain ⟨j,v,q⟩ := C.represents ⟨b,hb⟩
  change C.energy i = a at u
  change C.energy j = b at v
  have e := h i j (by rwa [u,v])
  rw [C.average_cell,u,v] at e
  exact (mul_eq_zero.mp e).resolve_left (by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p).ne')
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr q).ne'))

end
end PathClock.Clock
