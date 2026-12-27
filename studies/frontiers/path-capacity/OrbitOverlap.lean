import Frontiers.path_capacity.extensions.EnergyClock

/-! The overlap is the characteristic function of the energy law.
Its squared modulus is the expected cosine of the energy difference
of two independent draws. -/
namespace PathClock
open Real Matrix SignalInfo SignalRead PathMoments PathCode Finset Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Clock
variable {d : ℕ} (C : Clock d)

def amplitude (s : ℝ) := ∑ i, (C.p i:ℂ) * wave (C.energy i * s)
def distance (s : ℝ) := arccos ‖C.amplitude s‖

theorem dot {n : ℕ} (t : Fin n → ℝ) (i j : Fin n) :
    SignalLab.overlap (C.vector ∘ t) i j = C.amplitude (t j - t i) := by
  apply sum_congr rfl
  intro k _
  have h : ((Real.sqrt (C.p k) : ℂ))^2 = C.p k := by exact_mod_cast Real.sq_sqrt (C.pos k)
  change star (C.vector (t i) k) * C.vector (t j) k = _
  simp only [vector,star_mul',Complex.star_def,Complex.conj_ofReal]
  rw [mul_sub,← wave_difference,Complex.star_def]
  linear_combination (starRingEnd ℂ (wave (C.energy k * t i)) * wave (C.energy k * t j)) * h

theorem elapsed (x y : Interval) :
    turn (C.source.state x) (C.source.state y) = C.distance (y.val-x.val) := by
  let t : Fin 2 → ℝ := ![x.val,y.val]
  have e := pure_root (C.units t) 0 1
  rw [SignalLab.closeness,C.dot] at e
  exact congrArg arccos e

theorem size (s : ℝ) : ‖C.amplitude s‖ ≤ 1 := by
  unfold amplitude
  exact (norm_sum_le _ _).trans (by
    simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (C.pos _),C.total,le_rfl])

theorem distance_zero : C.distance 0 = 0 := by
  have z : wave 0 = 1 := by simp [wave]
  simp only [distance,amplitude,mul_zero,z,mul_one,← Complex.ofReal_sum,C.total,
    Complex.ofReal_one,norm_one,arccos_one]

theorem regular : Continuous C.distance := by
  unfold distance amplitude wave
  fun_prop

theorem pair_sum (s : ℝ) : ‖C.amplitude s‖ ^ 2 =
    ∑ i, ∑ j, C.p i * C.p j * cos ((C.energy j - C.energy i) * s) := by
  let f := fun i => (C.p i:ℂ) * wave (C.energy i * s)
  have z : ‖C.amplitude s‖^2 = (star (C.amplitude s) * C.amplitude s).re := by
    rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  rw [z]
  change (star (∑ i, f i) * ∑ j, f j).re = _
  rw [star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have e : star (f i) * f j = ((C.p i * C.p j : ℝ):ℂ) * wave ((C.energy j - C.energy i) * s) := by
    unfold f
    rw [star_mul',Complex.ofReal_mul,sub_mul,← wave_difference]
    simp only [Complex.star_def,Complex.conj_ofReal]
    ring
  rw [e,Complex.re_ofReal_mul,wave_re]

end Clock
end
end PathClock
