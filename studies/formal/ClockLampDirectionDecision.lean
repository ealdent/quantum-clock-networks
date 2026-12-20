import Formal.ClockLampDirectionTolerance

/-!
One decision rule works at every origin. The tolerance
is strictly positive at every resolved step. Its value
here is existential, independent of the numerical check.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

theorem decide_direction (o : Setting α β) (p : Resolved a h) :
    ∃ (D : (Fin 14 → ℝ) → Bool) (ε : ℝ), 0 < ε ∧
      ∀ (t : ℝ) (f : Bool) (x : Fin 14 → ℝ), Close x α β a h t f ε → D x = f := by
  have g := survives o
  unfold triangle at g
  obtain ⟨l,k⟩ := mul_ne_zero_iff.mp g
  obtain ⟨i,j⟩ := mul_ne_zero_iff.mp l
  obtain ⟨L,r,v,f⟩ := one_line (r:=16/100) o p (by decide) i (by norm_num)
  obtain ⟨M,s,w,d⟩ := one_line (r:=55/100) o p (by decide) j (by norm_num)
  obtain ⟨N,t,y,b⟩ := one_line (r:=70/100) o p (by decide) k (by norm_num)
  exact ⟨fun x => classify α β (L x*M x*N x),min r (min s t),lt_min v (lt_min w y),
    fun a u x e => robust o (f x a u (e.smaller (min_le_left _ _)))
      (d x a u (e.smaller ((min_le_right _ _).trans (min_le_left _ _))))
      (b x a u (e.smaller ((min_le_right _ _).trans (min_le_right _ _))))⟩

theorem separated (o : Setting α β) (p : Resolved a h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t u, ∃ i < 14,
      ε < |record α β a h t true i - record α β a h u false i| := by
  obtain ⟨D,ε,w,z⟩ := decide_direction o p
  refine ⟨ε,w,fun t u => ?_⟩
  by_contra! l
  let x := fun i : Fin 14 => record α β a h t true i.val
  have j := z t true x (fun _ => by simp only [x,sub_self,abs_zero];exact w.le)
  have m := z u false x (fun i => l i.val i.isLt)
  exact Bool.noConfusion (j.symm.trans m)

end ClockNetwork.LampDirection
