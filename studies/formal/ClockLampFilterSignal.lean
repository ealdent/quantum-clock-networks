import Formal.ClockLampFilterTransfer

/-!
Apply the three decimal filters to the noiseless
observations. Leakage from all fourteen frequencies
is bounded uniformly in the origin and direction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampDirection Density
variable {a h : ℝ} {e : Edge} {z w : ℂ}
open LampReturn LampLimit
open scoped ComplexConjugate
variable {α β : ℂ} {t : ℝ} {f b : Bool}

def read (m : Fin 3) (x : Fin 14 → ℝ) := ∑ k, coefficient m k * x k

def trace (α β : ℂ) (a h t : ℝ) (f : Bool) (k : Fin 14) := record α β a h t f k.val

theorem read_trace (o : Setting α β) (m : Fin 3) :
    read m (trace α β a h t f) =
      ∑ e ∈ lines, data α β a t f e * selector m (rotation (frequency a e) h) := by
  simp only [read,trace,LampDirection.record,series o,Onset.signal,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [selector,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have r : rotation (frequency a e) (i.val*h) = rotation (frequency a e) h ^ i.val := by
    rw [Density.power]
    unfold rotation
    ring_nf
  rw [r]
  ring

theorem pick (m : Fin 3) (c : Edge → ℂ) :
    ∑ e ∈ lines, c e * point m e = c (target m) := by
  simp [point,mul_ite,inside]

theorem bounded (C : Calibrated α β a) (e : Edge) : ‖data α β a t f e‖ ≤ 2 := by
  have u (i : Fin 5) : ‖(LampLimit.mass i:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (LampReturn.positive _)]
    exact (single_le_sum (fun j _ => (LampReturn.positive j).le)
      (mem_univ i)).trans_eq C.mass
  have l (i : Fin 5) : ‖tag α β i‖ = 1 := length_one (LampDirection.unit C.toSetting i)
  rw [absolute,LampDirection.line,norm_mul,norm_mul]
  have b := norm_sub_le (1:ℂ) (tag α β e.1 * conj (tag α β e.2))
  rw [norm_one,norm_mul,RCLike.norm_conj,l,l] at b
  exact (mul_le_mul (mul_le_one₀ (u _) (norm_nonneg _) (u _)) b (norm_nonneg _)
    zero_le_one).trans_eq (by norm_num)

theorem leakage (C : Calibrated α β a) (p : a*h = 864/125) (m : Fin 3) :
    ‖read m (trace α β a h t f) - data α β a t f (target m)‖ ≤ 28/10^6 := by
  rw [read_trace C.toSetting,← pick m (data α β a t f),← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have q (e : Edge) (l : e ∈ lines) :
      ‖data α β a t f e * selector m (rotation (frequency a e) h) -
        data α β a t f e * point m e‖ ≤ 2*(1/10^6) := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (bounded C _) (transfer m p l) (norm_nonneg _) (by norm_num)
  apply (sum_le_sum q).trans
  rw [sum_const,count,nsmul_eq_mul]
  norm_num

end ClockNetwork.LampFilter
