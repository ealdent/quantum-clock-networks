import Formal.ClockInterveneBatchScore

/-! All settings, repetitions and fixed comparisons are simulated by one pair of separately stationary sources when no compensating transition exists. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {m : ℕ} (J : Laws A B C D)
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable {ρ : Table (A × B)} {τ : Table (C × D)}

theorem unchanged (h : ¬ J.active ρ τ) (t : ℝ) (q : Question m)
    {P : Table (A × C)} {Q : Table (B × D)}
    (a : Invariant J.firstSite P) (b : Invariant J.secondSite Q) :
    weight (readout J (cut J.clocks ρ) (cut J.meters τ) t q) (tensor P Q) =
      weight (readout J ρ τ t q) (tensor P Q) := by
  refine J.visible_weight (fun x y e => ?_) a b
  simp only [readout,arrange,tensor,withProgram,driven,mul_assoc]
  exact congrArg (_ * ·) (J.invisible h e)

theorem simulated (h : ¬ J.active ρ τ) (t : ℝ) (T : Schedule J) (m n : ℕ) :
    predicted J (cut J.clocks ρ) (cut J.meters τ) t T m n =
    predicted J ρ τ t T m n := by
  have f : roundLaw (m := m) J (cut J.clocks ρ) (cut J.meters τ) t T =
      roundLaw J ρ τ t T := by
    funext q v
    unfold roundLaw answers joint
    apply prod_congr rfl
    intro i _
    exact congrArg Complex.re (unchanged J h t q
      (lawful (T i).left (v i).1) (lawful (T i).right (v i).2))
  exact congrArg (sequenceLaw n) f

theorem capped (s : State ρ) (u : State τ) (h : ¬ J.active ρ τ)
    (t : ℝ) (T : Schedule J) (m n : ℕ) :
    let model := predicted J ρ τ t T m n
    score difference model model ≤ ceiling m := by
  rw [← simulated J h t T m n]
  apply bounded _ _ (prediction_ok J (cut_state _ s) (cut_state _ u) _ T n)
  intro q w d
  have k := blind (J.h ∘ Prod.fst) (J.k ∘ Prod.snd) t d (fixed J.clocks ρ)
  simp only [predicted,sequenceLaw,roundLaw,readout,k]

/-- Equivalence within the stated physical experiment, with no lower
bound on the size of a nonzero signal. -/
theorem score_test (s : State ρ) (u : State τ) :
    J.active ρ τ ↔ ∀ ε : ℝ, 0 < ε →
    ∃ (m n : ℕ) (t : ℝ) (T : Schedule J), 1 < m ∧ 0 < n ∧ ceiling m < ε ∧
      let model := predicted J ρ τ t T m n
      1 - ε < score difference model model := by
  constructor
  · intro w ε e
    obtain ⟨T,Δ,_,v⟩ := exponential J s u w
    obtain ⟨m,h,c⟩ := limit ε e
    obtain ⟨r,a,b,l⟩ := v m (by omega)
    obtain ⟨n,k,y⟩ := repeat_enough a b e (m-1)
    exact ⟨m,n,step m Δ,T,h,k,c,lt_of_lt_of_le (sub_lt_sub_left y 1) (l n k)⟩
  intro f
  by_contra h
  obtain ⟨m,n,t,T,_,_,a,b⟩ := f (1/2) (by norm_num)
  exact (lt_irrefl _ <| a.trans_le ((by norm_num : (1:ℝ)/2 ≤ 1-1/2).trans
    (b.le.trans (capped J s u h t T m n))))
end Decision

end ClockNetwork.Intervene.Visibility
