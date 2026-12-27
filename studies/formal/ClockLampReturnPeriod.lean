import Formal.ClockLampPathClock

/-!
Two integer-independent angular frequencies can complete whole
cycles simultaneously only at zero. All three unmodified tail
coefficients of the five-word clock can therefore align only there.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}

theorem cycle {ω : ℝ} (e : rotation ω t = 1) : ∃ k : ℤ, ω*t = k*(2*Real.pi) := by
  obtain ⟨k,u⟩ := Complex.exp_eq_one_iff.mp e
  have y := congrArg Complex.im u
  rw [← mul_assoc,Complex.mul_I_im,Complex.mul_I_im,Complex.ofReal_re] at y
  refine ⟨k,?_⟩
  norm_num [Complex.mul_re] at y
  linarith

theorem no_period {ω : Fin 2 → ℝ} (g : Independent ω)
    (u : rotation (ω 0) t = 1) (v : rotation (ω 1) t = 1) : t = 0 := by
  obtain ⟨k,h⟩ := cycle u
  obtain ⟨l,j⟩ := cycle v
  by_contra n
  have f : ∑ i, ((![l,-k] i : ℤ):ℝ)*ω i = 0 := by
    apply mul_right_cancel₀ n
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_neg,
      add_mul,mul_assoc,h,j,zero_mul]
    ring
  have b : k = 0 := by simpa using g _ f 1
  have c : ω 0 = 0 := by
    rw [b,Int.cast_zero,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right n
  have r := g ![1,0] (by simp [Fin.sum_univ_two,c]) 0
  simp at r

theorem tail (h : a ≠ 0) (e : LampLimit.dial five a t 2 = LampLimit.dial five a t 4)
    (f : LampLimit.dial five a t 3 = LampLimit.dial five a t 4) : t = 0 := by
  let z : Fin 2 → Fin 4 := ![2,3]
  have g := Density.subset (four_independent h) z (by
    change ∀ i j, z i = z j → i = j
    decide)
  have p (x y : ℝ) (l : rotation (-(a*x)) t = rotation (-(a*y)) t) :
      rotation (-a*(x-y)) t = 1 := by
    rw [show -a*(x-y) = -(a*x) - -(a*y) by ring,Density.sub,l,← Density.add]
    simp [rotation]
  exact no_period g (p (five 2) (five 4) e) (p (five 3) (five 4) f)

end ClockNetwork.LampReturn
