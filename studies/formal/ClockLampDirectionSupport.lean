import Formal.ClockLampDirectionSign

/-!
The three unmodified levels do not interfere in the
difference. Fourteen signed frequencies remain, even
though each individual lamp has up to 21 frequencies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

def active (e : Edge) := e.1 ≠ e.2 ∧ (e.1 < 2 ∨ e.2 < 2)

instance : DecidablePred active := by unfold active; infer_instance

def lines := univ.filter active

theorem count : lines.card = 14 := by decide

theorem off (o : Setting α β) (e : Edge) (l : e ∉ lines) : line α β e = 0 := by
  obtain ⟨i,j⟩ := e
  have w (i : Fin 5) (m : ¬ i < 2) : tag α β i = 1 := by
    fin_cases i <;> simp +decide [tag,mask] at m ⊢
  by_cases h : i = j
  · subst j
    rw [line,unit_pair (unit o i),sub_self,mul_zero]
  simp [lines,active,h] at l
  rw [line,w i (not_lt.mpr l.1),w j (not_lt.mpr l.2),map_one,one_mul,sub_self,mul_zero]

def frequency (a : ℝ) (e : Edge) := a*(five e.2-five e.1)

theorem expand (u z : Fin 5 → ℂ) :
    (Complex.normSq (pulse u z):ℂ) =
      ∑ i, ∑ j, u i*conj (u j)*(z i*conj (z j)) := by
  rw [← Complex.mul_conj]
  simp only [pulse,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair (a t : ℝ) (i j : Fin 5) :
    LampLimit.dial five a t i * conj (LampLimit.dial five a t j) =
      rotation (frequency a (i,j)) t := by
  rw [LampLimit.dial,LampLimit.dial,flip_time,← Density.add]
  congr 2
  unfold frequency
  ring

theorem spectrum (o : Setting α β) (a t : ℝ) :
    (difference α β a t:ℂ) = Onset.signal lines (frequency a) (line α β) t := by
  unfold Onset.signal
  have g : lines ⊆ (univ : Finset Edge) := subset_univ _
  rw [sum_subset g (fun e _ j => by rw [off o e j,zero_mul]),Fintype.sum_prod_type,
    LampReturn.difference,LampReturn.response,LampReturn.response,Complex.ofReal_sub,expand,expand,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_mul,pair,← as_delta]
  rfl

end ClockNetwork.LampDirection
