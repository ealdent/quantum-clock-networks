import Formal.ClockWitnessDominant

/-!
Use one physical memory state for each selected energy.
The amplitude is constant within each ordinary diagonal.
Its sum and its squared norm give different factors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

variable (C : Family (ZMod d) Y) (v : ZMod d → ℝ)
def scale (v : ZMod d → ℝ) (q : ZMod d) := amp d * (v q:ℂ) / capacity q

def strip (i j : ZMod d) : Y → ℂ :=
  if i ∈ majority (i-j) then scale v (i-j) • C.vec (translate (i-j)) else 0

variable (q : ZMod d)
theorem strip_eq (i : ZMod d) :
    strip C v i (i-q) =
      if i ∈ majority q then scale v q • C.vec (translate q) else 0 := by
  rw [strip,sub_sub_cancel]

theorem only_majority : univ.filter (fun i => i ∈ majority q) = majority q := by ext;simp

theorem uniform_amplitude :
    amp d • (∑ i, strip C v i (i-q)) = (v q:ℂ) • C.vec (translate q) := by
  simp only [strip_eq,← sum_filter,only_majority,sum_const,majority_card]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,smul_smul]
  congr 1
  have b : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have a : (count q:ℂ) ≠ 0 := by exact_mod_cast (count_pos q).ne'
  rw [scale,capacity,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  linear_combination (norm := (field_simp; ring)) ((d:ℂ) * v q) * (amp_norm (d:=d))

theorem strip_weight :
    (∑ i, weight (strip C v i (i-q))) = (capacity q)⁻¹ * v q ^ 2 := by
  have h : weight (C.vec (translate q)) = 1 := by
    apply Complex.ofReal_injective
    rw [← dot_self,C.orth,if_pos rfl,Complex.ofReal_one]
  have g (a : ℂ) : weight (a • C.vec (translate q)) = Complex.normSq a := by
    simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum]
    rw [show ∑ y, Complex.normSq (C.vec (translate q) y) = 1 from h,mul_one]
  have e : weight (0 : Y → ℂ) = 0 := by simp [weight]
  simp only [strip_eq,apply_ite weight,e,g,← sum_filter,only_majority,sum_const,majority_card,
    nsmul_eq_mul,scale,map_mul,Complex.normSq_div,amp_unit,Complex.normSq_ofReal]
  have a : (count q:ℝ) ≠ 0 := by exact_mod_cast (count_pos q).ne'
  have b : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [capacity]
  field_simp

end ClockNetwork.Witness
