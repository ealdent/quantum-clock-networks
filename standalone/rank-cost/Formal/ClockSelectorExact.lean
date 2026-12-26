import Formal.ClockSelectorGradient

/-!
On an arbitrary superposition of legal fronts, evaluation
of all local tests gives exactly the unweighted path form.
There is no omitted endpoint energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (C : Family Bool Y) (a : Cut m → ℂ) (i j : Fin m)

theorem pass_path :
    (leakage C i).act (path C a) = 0 ∧ (forbid C i j).act (path C a) = 0 := by
  rw [path,expand_eq,map_sum,map_sum]
  constructor
  · apply sum_eq_zero
    intro k _
    simp only [map_smul,track,no_leakage,smul_zero]
  apply sum_eq_zero
  intro k _
  rw [map_smul]
  change a k • (forbid C i j).act (string C (before k)) = _
  rw [forbid_act,if_neg (fault_free k i j),smul_zero]

def link (i : Fin m) := string C (before i.castSucc) - string C (before i.succ)

theorem link_mass : weight (link C i) = 2 := by
  apply Complex.ofReal_injective
  have p : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  rw [← dot_self,link,dot_sub_r,dot_sub_l,dot_sub_l]
  simp [string_dot,front_inj.eq_iff,p,Ne.symm p]
  norm_num

theorem step_path : (move C i).act (path C a) = slope a i • link C i := by
  let L := fun k => a k • (move C i).act (string C (before k))
  have p : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have h : (move C i).act (path C a) =
      ∑ k ∈ ({i.castSucc,i.succ} : Finset (Cut m)), L k := by
    rw [path,expand_eq,map_sum]
    simp only [map_smul]
    change (∑ k, L k) = _
    symm
    apply sum_subset (subset_univ _)
    intro k _ hk
    have e : ¬Enabled (before k) i := by simpa [enabled_iff,not_or] using hk
    simp only [L,move_act,if_neg e,smul_zero]
  rw [h,sum_pair p]
  dsimp only [L,link,slope]
  rw [move_act,if_pos (at_start _),forward_edge,move_act,if_pos (at_end _),
    backward_edge,sub_smul,← neg_sub (string C (before i.castSucc)) (string C (before i.succ)),
    smul_neg,← sub_eq_add_neg]

theorem path_move :
    (1/2:ℝ) * (move C i).cost (path C a) = Complex.normSq (slope a i) := by
  rw [Test.cost,step_path,show weight (slope a i • link C i) =
    Complex.normSq (slope a i) * weight (link C i) from scaled_weight _ _,link_mass]
  ring

theorem exact_energy : loss C (path C a) = strain a := by
  have l (i : Fin m) : (leakage C i).cost (path C a) = 0 :=
    (Test.zero ..).mpr (pass_path C a i i).1
  have f (i j : Fin m) : (forbid C i j).cost (path C a) = 0 :=
    (Test.zero ..).mpr (pass_path C a i j).2
  simp only [loss,l,f,sum_const_zero,zero_add,mul_sum,path_move]
  rfl

end ClockNetwork.Selection
