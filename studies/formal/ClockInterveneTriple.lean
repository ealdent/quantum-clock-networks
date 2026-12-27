import Formal.ClockInterveneCapacity

/-! Three levels. The wrong register supplies every required gap,
including its sign. It still misses one third of the witness at the
correct population. Reflecting the middle level repairs the register. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

def levels : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 3

def wrong := required levels
def rightWay (i : Fin 3) := 6 - wrong i

theorem levels_inj : Function.Injective levels := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [levels]

theorem gaps_match (i j : Fin 3) :
    wrong i - wrong j = required levels i - required levels j ∧
    rightWay j - rightWay i = required levels i - required levels j := by
  simp [wrong,rightWay]

theorem wrong_missing : ¬ Fits (required levels) wrong := by
  rintro ⟨t,g⟩
  have m (i : Fin 3) : wrong i = 0 ∨ wrong i = 2 ∨ wrong i = 6 := by
    fin_cases i <;> norm_num [wrong,required,levels]
  have p (i : Fin 3) : 0 ≤ wrong i ∧ wrong i ≤ 6 := by
    rcases m i with a|a|a <;> constructor <;> linarith
  obtain ⟨i,u⟩ := g 0
  obtain ⟨j,v⟩ := g 1
  obtain ⟨k,w⟩ := g 2
  norm_num [required,levels] at u v w
  rcases m j with a|a|a <;> linarith [p i,p k]

theorem gap_counterexample :
    (¬ ∃ σ, Possible levels wrong σ ∧ Same σ (freshSource (Fin 3))) ∧
       ∃ σ, Possible levels rightWay σ ∧ Same σ (freshSource (Fin 3)) := by
  rw [capacity_iff levels_inj,capacity_iff levels_inj]
  exact ⟨wrong_missing,6,fun i => ⟨i,by simp [rightWay,wrong]⟩⟩

theorem third {σ : Table (Four (Fin 3))} (s : Possible levels wrong σ) :
    bright screen σ ≤ 2 * mass screen σ := by
  obtain ⟨_,n,p,_,_,V,_,_,_,rfl⟩ := s
  have b (t : ℝ) : (covers (required levels) wrong t).card ≤ 2 := by
    have e := missing wrong_missing t
    rw [Fintype.card_fin] at e
    omega
  simpa using carrier_bound screen n p V b

end ClockNetwork.Intervene.Carrier
