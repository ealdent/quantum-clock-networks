import Formal.ClockOffsetUpperMass

/-!
Putting perpendicular inputs on both ports saturates
the entire allowance. This gives an absolute energy
scale with no growing factor in the number of settings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (q : Top) (v : Device d X → ℂ)
variable (z : Policy d) (i : Bool)
theorem high_port (l : Flags) (y : ZMod d) (k : Device d X) (h : ready i l) :
    port (highState A B q v z) i l y k =
      alternating A B q v (arrange i 0 y) l k • line z i y := by
  funext x
  simp only [port,highState,Pi.smul_apply,smul_eq_mul,line]
  rw [mul_comm]
  have g : alternating A B q v (arrange i x y) l =
      alternating A B q v (arrange i 0 y) l := by
    rcases l with ⟨_|_,_|_,_|_⟩ <;> cases i <;> simp [ready,arrange,alternating,carry] at *
  rw [g]

theorem all_cost (φ : Source d) (h : ∀ y, dot φ (line z i y) = 0) :
    localCost i (pin φ) (highState A B q v z) =
      ∑ p, available (row (highState A B q v z) p) i := by
  apply source_full
  intro l t y k
  rw [high_port A B q v z i l y k t,Selection.dot_scale_r,h,mul_zero]

theorem available_scale (p : Choice d) :
    available (row (highState A B q v z) p) i =
      Complex.normSq (z p)*available (alternating A B q v p) i := by
  rw [available,available,high_row,mul_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp only [Pi.smul_apply,smul_mass,mul_zero]

theorem high_weight (hv : weight v = 1) :
    weight (highState A B q v z) = weight z * q.size := by
  rw [mass_split]
  simp only [high_row,Pi.smul_apply,smul_mass,← mul_sum,high_total A B q v _ hv,← sum_mul]
  rfl

theorem saturate (φ ψ α β : Source d) (hv : weight v = 1) (o : dot (initialState A B) v = 0)
    (f : dot φ α = 0) (g : dot ψ β = 0) :
    energy A B φ ψ (highState A B q v (inputs α β)) =
      q.level * weight (highState A B q v (inputs α β)) := by
  have a (y) : dot φ (line (inputs α β) true y) = 0 := by
    rw [show line (inputs α β) true y = β y • α from by
      funext x;simp [line,inputs,arrange,pairWave,mul_comm],Selection.dot_scale_r,f,mul_zero]
  have b (x) : dot ψ (line (inputs α β) false x) = 0 := by
    rw [show line (inputs α β) false x = α x • β from rfl,Selection.dot_scale_r,g,mul_zero]
  rw [energy,all_cost A B q v _ true φ a,all_cost A B q v _ false ψ b,high_weight A B q v _ hv,
    cost,← sum_add_distrib,← sum_add_distrib,weight,sum_mul,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [available_scale,available_scale,high_row,mul_left_comm,← high_allowance A B q v p hv o,
    allowance,rowCost,mul_add,mul_add,mul_sum]
  simp only [scaled,smul_mass]

end ClockNetwork.Offset
