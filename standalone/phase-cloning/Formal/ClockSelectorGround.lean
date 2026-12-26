import Formal.ClockSelectorExact

/-!
The unique zero ray of the selector. We obtain both the
energy statement and the exact operator kernel for any number
of cells, including the empty product.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (C : Family Bool Y) (u : ArraySpace m Y → ℂ)

def ideal (m : ℕ) := path C (fun _ : Cut m => amp (m+1))

theorem ideal_unit (m : ℕ) : weight (ideal C m) = 1 := by
  rw [ideal,track_unit]
  simp only [weight,amp_unit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_one_div_cancel (by positivity)

theorem flat (a : Cut m → ℂ) (e : strain a = 0) : a = fun _ => a 0 := by
  have k := (weight_zero (slope a)).mp e
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have t : a i.castSucc - a i.succ = 0 := congrFun k i
    exact (sub_eq_zero.mp t).symm.trans ih

theorem residual : weight (u - path C (profile C u)) = weight u - weight (profile C u) := by
  have h := (track C m).split u u
  rw [dot_self,dot_self,dot_self,← Complex.ofReal_sub,Complex.ofReal_inj] at h
  exact h

theorem minimized (z : loss C u = 0) : ∃ b, u = path C (fun _ : Cut m => b) := by
  have r := coercive C u
  rw [← residual,z] at r
  obtain ⟨x,y⟩ := (add_eq_zero_iff_of_nonneg (weight_nn _) (show 0 ≤ strain (profile C u)
    from weight_nn _)).mp (le_antisymm r (add_nonneg (weight_nn _) (weight_nn _)))
  refine ⟨profile C u 0,?_⟩
  exact (sub_eq_zero.mp ((weight_zero _).mp x)).trans (congrArg (path C) (flat _ y))

theorem scale (c : ℂ) (m : ℕ) :
    c • ideal C m = path C (fun _ : Cut m => c * amp (m+1)) := by
  rw [ideal,path,path,expand_eq,expand_eq,smul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_smul]

theorem kernel_eq (z : ∃ c : ℂ, u = c • ideal C m) : selector C m u = 0 := by
  obtain ⟨c,rfl⟩ := z
  let a : Cut m → ℂ := fun _ => c * amp (m+1)
  rw [scale]
  have l (i : Fin m) : (leakage C i).square (path C a) = 0 := by
    change (leakage C i).back ((leakage C i).act _) = _
    rw [(pass_path C a i i).1,map_zero]
  have f (i j : Fin m) : (forbid C i j).square (path C a) = 0 := by
    change (forbid C i j).back ((forbid C i j).act _) = _
    rw [(pass_path C a i j).2,map_zero]
  have g (i : Fin m) : (move C i).square (path C a) = 0 := by
    change (move C i).back ((move C i).act _) = _
    rw [step_path,show slope a i = 0 from sub_self _,zero_smul,map_zero]
  change selector C m (path C a) = 0
  simp only [selector,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,l,f,g,
    sum_const_zero,add_zero,smul_zero]

theorem ground_iff : loss C u = 0 ↔ ∃ c : ℂ, u = c • ideal C m := by
  constructor
  · intro z
    obtain ⟨b,rfl⟩ := minimized C u z
    have p : amp (m+1) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    refine ⟨b / amp (m+1),?_⟩
    rw [scale,div_mul_cancel₀ _ p]
  intro p
  apply Complex.ofReal_injective
  rw [← expectation,kernel_eq C u p]
  simp [dot]

theorem kernel_iff : selector C m u = 0 ↔ ∃ c : ℂ, u = c • ideal C m := by
  refine ⟨fun z => (ground_iff C u).mp ?_,kernel_eq C u⟩
  apply Complex.ofReal_injective
  rw [← expectation,z]
  simp [dot]

end ClockNetwork.Selection
