import Formal.ClockOnsetRare

/-!
A three-frequency counterexample at the level of actual probabilities. The same selection rate applies to both settings, so a change of overall selection rate cannot explain the difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
namespace Example

def weak (n : ℕ) : ℝ := (1/((n:ℝ)+1))/2
def select (n : ℕ) (t : ℝ) := weak n + (1 - Real.cos t)/4
def contrast (n : ℕ) (t : ℝ) := weak n / select n t
def spectrum : Finset ℝ := {-1,0,1}

theorem constant (x : ℝ) : Limited spectrum (fun _ => x) := by
  simpa [rotation] using Modes.single (x:ℂ) (show (0:ℝ) ∈ spectrum by simp [spectrum])

theorem small_spectrum (n : ℕ) : Limited spectrum (select n) := by
  have p := Modes.single (-(1:ℂ)/8) (show (1:ℝ) ∈ spectrum by simp [spectrum])
  have m := Modes.single (-(1:ℂ)/8) (show (-1:ℝ) ∈ spectrum by simp [spectrum])
  have q : Modes spectrum (fun _ => ((weak n+1/4:ℝ):ℂ)) := constant _
  unfold Limited
  convert q.join (p.join m) using 1
  funext t
  simp only [select,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_sub,
    Complex.ofReal_cos,Complex.cos,rotation,neg_mul,one_mul,Complex.ofReal_neg]
  push_cast
  ring

theorem ok (n : ℕ) (t : ℝ) : 0 < weak n ∧ weak n ≤ select n t ∧ select n t ≤ 1 := by
  have u : 0 < weak n := by unfold weak;positivity
  have l : weak n ≤ 1/2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
    exact div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))
  unfold select
  exact ⟨u,by linarith [Real.cos_le_one t],by linarith [Real.neg_one_le_cos t]⟩

theorem now (n : ℕ) : contrast n 0 = 1 := by
  simp [contrast,select,div_self (ok n 0).1.ne']

theorem rare : Tendsto (fun n => select n 0) atTop (𝓝 0) := by
  simpa [select,weak] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2

theorem earlier : Quiet contrast (-Real.pi) (-Real.pi/2) := by
  intro t v
  have c : Real.cos t ≤ 0 := by
    rw [← Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [v.2])
      (by linarith [v.1,Real.pi_pos])
  have z : Tendsto (fun n => weak n * 4) atTop (𝓝 0) := by
    simpa [select] using rare.mul_const 4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
  · intro n
    obtain ⟨k,b,_⟩ := ok n t
    exact div_nonneg k.le (k.le.trans b)
  intro n
  have k := (ok n t).1
  have d : 1/4 ≤ select n t := by unfold select;linarith
  change weak n / select n t ≤ weak n * 4
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Example

end ClockNetwork.Onset
