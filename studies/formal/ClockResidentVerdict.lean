import Formal.ClockResidentSix

/-! Complete comparison. All visible quadratic forms agree. Reading
the actual lamp words gives the baseline neighbour score. Reading the
hidden signs gives the optimal value among all states passing the
specified tests of the visible notebook. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open Finset
variable {n : ℕ} [NeZero n] {R : Type} [Fintype R]

def rate (win : Task n) (F : State n R) (p : R → Legal n) :=
  success win F p / (∑ r, ∑ w, Complex.normSq (F w r))

theorem honest (h : 2 ≤ n) (p : Mask n → Legal n) :
    rate near lamps p = 1/(n:ℝ) := by
  have flat (w : Word n) (x : Mask n) : Complex.normSq (lamps w x) = (1/2:ℝ)^n := by
    have v (a b : Bool) : Complex.normSq (entry a b) = 1/2 := by
      cases a <;> cases b <;> simp [entry,StillGround.sign,Complex.normSq_ofReal,q_sq]
    simp [lamps,H,map_prod,v]
  have two (b : Legal n) :
      (∑ a : Legal n, if near a b then (1:ℝ) else 0) = 2 := by
    have ne : Panel.shift b ≠ Panel.shift.symm b :=
      fun e => (alternatives h _ b.property).2.2 (congrArg Subtype.val e)
    let S := ({Panel.shift b,Panel.shift.symm b} : Finset (Legal n))
    simp only [near,decide_eq_true_eq,Panel.adjacent h,show ∀ v,
      (v = Panel.shift b ∨ v = Panel.shift.symm b) ↔ v ∈ S by intro v; simp [S]]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [S,ne]
  have each (x : Mask n) :
      (∑ w : Word n, if near w.1 (p x) then Complex.normSq (lamps w x) else 0) = 2 := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (two (p x))
    cases w : near a (p x) <;> simp [flat,w,Mask,StillGround.Cube,one_div]
  rw [rate,total lamps original,success]
  simp only [each,sum_const,card_univ,nsmul_eq_mul]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  simp [Mask,StillGround.Cube]
  field_simp

theorem guarantee (h : 2 ≤ n) (win : Task n) (a : ℕ) (k : optimum win = a) :
    (∀ (F : State n R) (_ : Checks F) (p : R → Legal n),
      rate win F p ≤ (a:ℝ)/(2*n*2^n)) ∧
      ∃ p : Mask n → Legal n, rate win marks p = (a:ℝ)/(2*n*2^n) := by
  constructor
  · intro F c p
    rw [rate,total F c,← k]
    exact div_le_div_of_nonneg_right (limit win F p h c) (by positivity)
  · obtain ⟨p,v⟩ := attain win h
    exact ⟨p,by rw [rate,total marks marked,v,k]⟩

theorem six (F : State 6 R) (c : Checks F) (p : R → Legal 6) :
    rate current F p ≤ 364/768 ∧ rate near F p ≤ 449/768 ∧ rate poorer F p ≤ 364/768 := by
  have v := (guarantee (by decide) _ _ six_here).1 F c p
  have w := (guarantee (by decide) _ _ six_near).1 F c p
  have t := (guarantee (by decide) _ _ six_poorer).1 F c p
  norm_num at v w t ⊢
  exact ⟨v,w,t⟩

theorem separation :
    (∀ p : Mask 6 → Legal 6, rate near lamps p = 1/6) ∧
    (∃ p : Mask 6 → Legal 6, rate near marks p = 449/768) ∧
    (∀ (I : Type) [Fintype I] (w : I → Word 6) (c : I → ℂ),
      Law.mass (fun x => ∑ i, c i * lamps (w i) x) =
      Law.mass (fun x => ∑ i, c i * marks (w i) x)) := by
  refine ⟨fun p => by simpa using honest (by decide) p,?_,fun _ _ w c => observer w c⟩
  obtain ⟨p,v⟩ := (guarantee (R := Unit) (by decide) _ _ six_near).2
  norm_num at v
  exact ⟨p,v⟩

end ClockNetwork.Resident.Ring.Label
