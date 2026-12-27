import Formal.ClockInterveneUniform

/-! The same four qubits and the same choices can pass *every*
conserving test if the two preparations may share correlations. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

variable {X Y : Type}

theorem cut_left [Fintype Y] (H : X → ℝ) (E : Y → ℝ) (ρ : Table (X × Y)) :
    left (cut (sumLaw H E) ρ) = cut H (left ρ) := by
  funext i j
  simp only [left,cut,sumLaw,add_left_inj]
  split <;> simp

theorem cut_right [Fintype X] (H : X → ℝ) (E : Y → ℝ) (ρ : Table (X × Y)) :
    right (cut (sumLaw H E) ρ) = cut E (right ρ) := by
  funext i j
  simp only [right,cut,sumLaw,add_right_inj]
  split <;> simp

theorem separate_cut [Fintype X] [Fintype Y] (H : X → ℝ) (E : Y → ℝ)
    {a : Table X} {b : Table Y} (s : State a) (r : State b) :
    separate (cut (sumLaw H E) (tensor a b)) = tensor (cut H a) (cut E b) := by
  rw [separate,cut_left,cut_right,(marginals s r).1,(marginals s r).2]

theorem cut_set (a b : Bool) (ρ : Table Box) :
    set a b (cut whole ρ) = cut whole (set a b ρ) := by
  funext i j
  simp only [set,cut]
  split <;> simp

theorem same_counts (ρ : Table Box) (a b r s : Bool) :
    count (cut whole ρ) a b r s = count ρ a b r s := by
  rw [count,cut_set,invariant_read (detector_fixed r s)]
  rfl

theorem rate_counts (ρ : Table Box) (a b : Bool) :
    rate (set a b ρ) = (count ρ a b false false).re + (count ρ a b true true).re := by
  simp only [rate,agreement,count,weight,Pi.add_apply,mul_add,sum_add_distrib,add_re]

theorem same_rate (ρ : Table Box) (a b : Bool) :
    rate (set a b (cut whole ρ)) = rate (set a b ρ) := by
  simp only [rate_counts,same_counts]

def shadow := cut whole target

theorem shadow_model : State shadow ∧ Invariant whole shadow ∧
    (∀ a b r s, count shadow a b r s = count target a b r s) ∧
    gap shadow rate = 1/2 ∧ ¬ Independent shadow := by
  have g : gap shadow rate = 1/2 := by
    rw [shadow,gap,same_rate,same_rate]
    exact target_optimal.2.2.1
  refine ⟨cut_state _ target_optimal.1,fixed _ _,same_counts _,g,?_⟩
  intro h
  rw [gap,same_input (ρ := shadow) (E := energy) (fixed whole target) h] at g
  norm_num at g

abbrev bellDiagonal := cut energy (pairDM false false)
def washed := tensor bellDiagonal bellDiagonal

theorem washed_state : State washed ∧ Invariant whole washed ∧ Independent washed :=
  ⟨tensor_state (cut_state _ (pair_state _ _)) (cut_state _ (pair_state _ _)),
    tensor_fixed (fixed _ _) (fixed _ _),
    prepared (cut_state _ (pair_state _ _)) (cut_state _ (pair_state _ _))⟩

theorem washed_eq : separate shadow = washed :=
  separate_cut energy energy (pair_state false false) (pair_state false false)

theorem washed_count (a b r s : Bool) : count washed a b r s = 1/4 := by
  have h : Balanced washed := by
    intro i j m
    apply twin_balanced false false i j
    intro zero
    simp only [washed,bellDiagonal,tensor,withProgram,cut] at m
    split_ifs at m <;> simp_all [twins,tensor,withProgram]
  rw [count_formula washed_state.1 h,four_terms]
  norm_num [signal,slot,washed,tensor,withProgram,bellDiagonal,cut,energy,sumLaw,
    charge,low,high,up,down,flip,pairDM,outer,bell]

theorem crossed_shadow (a b r s : Bool) :
    count (cross (tensor shadow shadow)) a b r s = 1/4 := by
  rw [cross_same,washed_eq,washed_count]

end ClockNetwork.Intervene.PairTest
