import Formal.ClockDensityKernel

/-!
Changing the target phases preserves every coefficient magnitude.
Their sum is at least one by evaluating the aligned polynomial at
time zero. Consequently some frequency has substantial amplitude.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {Y : Type} [Fintype Y] {ω : Y → ℝ}
open scoped ComplexConjugate

variable {z : Y → ℂ}

theorem magnitude (s : ∀ i, ‖z i‖ = 1) (n : ℕ) (k : Box Y n) :
    ‖coefficient n z k‖ = ‖coefficient n (fun _ => 1) k‖ := by
  unfold coefficient
  rw [norm_prod,norm_prod]
  apply prod_congr rfl
  intro i _
  simp [factor,s i]

theorem total (s : ∀ i, ‖z i‖ = 1) (n : ℕ) :
    1 ≤ ∑ k, ‖coefficient n z k‖ := by
  have u := expansion n (fun _ : Y => 0) (fun _ => 1) 0
  have j : ((1:ℂ)+1)/2 = 1 := by norm_num
  simp [wave,amplitude,mid,rotation,j] at u
  calc
    (1:ℝ) = ‖∑ k, coefficient n (fun _ : Y => 1) k‖ := by rw [← u,norm_one]
    _ ≤ _ := by simp_rw [magnitude s]; exact norm_sum_le _ _

theorem large (s : ∀ i, ‖z i‖ = 1) (n : ℕ) {q : ℝ}
    (d : (n+1:ℝ)^Fintype.card Y * q < 1) :
    ∃ k, q < ‖coefficient n z k‖ := by
  by_contra! b
  have l := (total s n).trans (sum_le_sum (s:=univ) fun i _ => b i)
  simp [Box] at l
  exact not_lt.mpr l d

end ClockNetwork.Density
