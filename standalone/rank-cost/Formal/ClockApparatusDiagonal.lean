import Formal.ClockApparatusIdle

/-!
Separate a coherent packet into its corresponding
orthogonal direction and the same correction along the
sum of all directions. This also measures near equality.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

open Flag

variable (d : ℕ) (η : ℝ)
def correction := (length0 d η-1)/d
theorem correction_nn : 0 ≤ correction d η := by
  have t := length_pos d η
  have u : 1 ≤ length0 d η := by
    nlinarith [length_sq d η,show (0:ℝ) ≤ d*η^2 by positivity]
  exact div_nonneg (sub_nonneg.mpr u) (by positivity)

variable [NeZero d]
theorem mean_decomp : meanLength d η = 1 + correction d η := by
  have w : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [meanLength,correction]
  field_simp
  ring

def diagonal := expand (axes d η).vec (fun _ => 1)

theorem diagonal_mass : dot (diagonal d η) (diagonal d η) = d := by
  rw [diagonal,Family.coordinates]
  simp [dot]

theorem idle_total (x : ZMod d) :
    diagonal d η (false,x) = (d:ℂ)*tilt d η*Meter.ket (0:ZMod d) x := by
  simp only [diagonal,axes,expand,rotated,packet,Bool.false_eq_true,if_false,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem tags_total (x : ZMod d) :
    diagonal d η (true,x) = ((length0 d η:ℂ))⁻¹ := by
  have w : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have e : ∑ i : ZMod d, Meter.ket i x = 1 := by
    rw [sum_eq_single x]
    · simp [Meter.ket]
    · exact fun i _ h => if_neg h
    simp
  simp [diagonal,axes,expand,rotated,packet,Flag.sharp,Flag.constant,sum_sub_distrib,cut,e]
  field_simp
  ring

variable {d : ℕ} [NeZero d]
theorem split_tag (i : ZMod d) : tag η i =
    fun z => (1:ℂ)*rotated η i z + (correction d η:ℂ)*diagonal d η z := by
  have w : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have g : (length0 d η:ℂ) ≠ 0 := by exact_mod_cast (length_pos d η).ne'
  funext ⟨b,x⟩
  cases b
  · rw [idle_total]
    simp only [tag,rotated,packet,Bool.false_eq_true,if_false,correction,tilt]
    push_cast
    field_simp
    ring
  rw [tags_total]
  simp only [tag,rotated,packet,if_true,Flag.sharp,Pi.sub_apply,Flag.constant,correction,cut]
  push_cast
  field_simp
  ring

end ClockNetwork.Apparatus
