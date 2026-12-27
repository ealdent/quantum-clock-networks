import Formal.ClockSeparableClockQuantum

/-!
Two correlated choices of full-strength phases and the
zero-response state suffice. Realize both complex numbers
as midpoints of pairs of points on circles of radius m.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}
variable {modes : I → Bool → ℂ} {levels : I → ℝ}

theorem chord {u : ℂ} (h : ‖u‖ ≤ m) :
    ∃ x y : ℝ, (m:ℂ)*(((1/2:ℝ):ℂ)*spin x + ((1/2:ℝ):ℂ)*spin y) = u := by
  have a := (norm_nonneg u).trans h
  rcases a.eq_or_lt with d|d
  · have e : u = 0 := norm_le_zero_iff.mp (h.trans d.ge)
    exact ⟨0,0,by rw [← d,Complex.ofReal_zero,zero_mul,e]⟩
  let v := Real.arccos (‖u‖/m)
  have e : spin v + spin (-v) = 2 * ((‖u‖/m:ℝ):ℂ) := by
    have b : Real.cos v = ‖u‖/m := Real.cos_arccos
      (by linarith [div_nonneg (norm_nonneg u) d.le]) ((div_le_one d).mpr h)
    rw [← conj_spin]
    apply Complex.ext <;> simp [(components _).1,b]
    ring
  refine ⟨u.arg + v,u.arg + (-v),?_⟩
  rw [ToneRead.add,ToneRead.add]
  apply Eq.trans _ (ToneRead.polar u)
  push_cast at e ⊢
  rw [mul_div_assoc' 2,eq_div_iff (show (m:ℂ) ≠ 0 by exact_mod_cast d.ne')] at e
  linear_combination spin u.arg / 2 * e

theorem reach (r : ℝ) (h : Quantum m z) : Make r m z := by
  choose x y e using fun j => chord (h.1 j)
  obtain ⟨σ,p,u,t,l⟩ := dark r
  have a : Make r 0 0 := ⟨σ,state_of_separable p,u,t,l⟩
  have k := mix (show 0 ≤ 1/2 by norm_num) (show 0 ≤ 1/2 by norm_num)
    (by norm_num) (extreme r x) (extreme r y)
  have b := mix ((norm_nonneg _).trans (h.1 true)) (sub_nonneg.mpr h.2)
    (by ring) k a
  simpa only [mul_one,show (1:ℝ)/2+1/2 = 1 by norm_num,mul_zero,add_zero,
    Pi.zero_apply,e] using b

theorem quantum (d : 0 < r) (m : ℝ) (z : Bool → ℂ) :
    ((∃ ρ, State ρ ∧ Fits r ρ m z) ↔ Quantum m z) ∧
    ((∃ ρ, Physical r ρ ∧ Fits r ρ m z) ↔ Quantum m z) := by
  have a : ∀ ρ, State ρ → Fits r ρ m z → Quantum m z := by
    intro ρ h f
    obtain ⟨m',z',u,g⟩ := universal r h
    obtain ⟨rfl,rfl⟩ := unique d f u
    exact g
  constructor
  · refine ⟨fun ⟨ρ,h,f⟩ => a ρ h f,fun g => ?_⟩
    obtain ⟨ρ,b,_,_,e⟩ := reach r g
    exact ⟨ρ,b,e⟩
  refine ⟨fun ⟨ρ,h,f⟩ => a ρ h.1 f,fun g => ?_⟩
  obtain ⟨ρ,b,u,v,e⟩ := reach r g
  exact ⟨ρ,⟨b,stationary u r,quiet u v⟩,e⟩

end ClockNetwork.SeparableClock
