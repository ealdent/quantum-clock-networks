import Formal.ClockPayloadErase

/-!
Full dephasing has a different effect. It spoils the off-diagonal
correlation of the sender even when its outgoing bit was never copied.
This contribution matters at finite size.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Intervention
variable (i : ZMod n) (v : Axes) (u : Psi n q) {z : Basis n q}

omit [NeZero q] in
theorem change_sender (k : priorCopy i z.2) : sendFlip i z ≠ z := by
  intro h
  have d := congrArg (fun a => sent a.2 i) h
  change sent (invert i z.2) i = sent z.2 i at d
  rw [invert_sent,if_pos rfl] at d
  exact changed (mt (sent_none ..).mp (sees_active k)) d

omit [NeZero q] in
theorem change_receiver (k : copied i z.2) : readFlip i z ≠ z ∧ readFlip i (sendFlip i z) ≠ z := by
  have d : slot (readFlip i z).2 (i+1) i = toggle (slot z.2 (i+1) i) := by
    simp [readFlip,switch_slot]
  have a : slot (readFlip i (sendFlip i z)).2 (i+1) i = toggle (slot z.2 (i+1) i) := by
    simp [readFlip,sendFlip,switch_slot]
  constructor
  · intro h; rw [h] at d; exact changed k d.symm
  intro h; rw [h] at a; exact changed k a.symm

def diagonal (x : Word (graph n) Bool) : ℝ :=
  1 - (if copied i x then 1 else 0) - (if priorCopy i x then 1 else 0) +
    (if chain i x then 1 else 0) + v.s * (if copied i x then 1 else 0)

omit [NeZero q] in
theorem inactive (a : Allowed z) :
    term i v (conditioned u id z) z = diagonal i v z.2 * u z := by
  rw [term,diagonal]
  have m : conditioned u id z z = u z := if_pos rfl
  by_cases k : copied i z.2
  · obtain ⟨r,s⟩ := change_receiver i k
    rw [if_pos k,matching i a k,m]
    by_cases p : priorCopy i z.2 <;> simp [conditioned,blockOf,r,s,k,p,chain]
  rw [if_neg k]
  by_cases p : priorCopy i z.2
  · simp [conditioned,blockOf,k,p,chain,change_sender i p]
  simp [k,p,m,chain]

theorem dephased (h : ∀ a, ¬Allowed a → u a = 0) :
    after i v u id = 2 * (weight u - chance u (copied i) - chance u (priorCopy i) +
      chance u (chain i) + v.s * chance u (copied i)) := by
  rw [select]
  congr 1
  simp only [weight,chance,hit,mul_sum,← sum_sub_distrib,← sum_add_distrib,id_eq]
  refine sum_congr rfl fun a _ => ?_
  by_cases b : Allowed a
  · rw [inactive i v u b,mul_left_comm,mul_comm (conj _),Complex.mul_conj,
      ← Complex.ofReal_mul,Complex.ofReal_re]
    unfold diagonal
    split_ifs <;> ring
  simp [h a b]

def noisy (b : ℝ) :=
  b * Bell.score (setup i v) u + (1-b) * after i v u id
def response (n : ℕ) (b : ℝ) := 2 * (1-oneP n-(1-b)*(oneP n-twoP n) +
  v.c * (b*twoP n) + v.s*oneP n)

theorem mixed (e : (n:ZMod q) ≠ 0) (a : weight u = 1)
    (g : localEnergy (fair _) u = 0) (b : ℝ) :
    noisy i v u b = response v n b := by
  have h (P) : chance u P = standard (fair _) P := by
    have k := accuracy (fair _) e u P a
    rw [g,mul_zero] at k
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))).symm
  have d : ∀ z, ¬ Allowed z → u z = 0 := by
    have k := g
    rw [← physical,ground_iff _ e] at k
    obtain ⟨f,rfl⟩ := k
    intro z p; exact if_neg p
  rw [noisy,dephased i v u d,score_ground i v e u a g,a,h,h,h,one_receipt,prior_receipt,
    two_receipts,response,result]
  ring

omit [NeZero n] [Fact (2 < n)] [NeZero q] in
section
def adjusted (n : ℕ) (b : ℝ) :=
  2*(1-oneP n-(1-b)*(oneP n-twoP n)+radial (oneP n) (b*twoP n))

theorem best_noise (n : ℕ) (b : ℝ) (k : 2 < n) :
    (∀ v, response v n b ≤ adjusted n b) ∧
    response (align (first_pos k) (b*twoP n)) n b = adjusted n b := by
  constructor
  · intro a
    rw [response,adjusted,add_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (maximum ..)) (by norm_num)
  rw [response,adjusted,add_assoc,aligned]

theorem six_noise {b : ℝ} (h : b ≤ 1) :
    2 < adjusted 6 b ↔ 5/6 < b := by
  have p : oneP 6 = 5/24 := by norm_num [oneP,casesCount,Nat.choose]
  have r : twoP 6 = 5/48 := by norm_num [twoP,casesCount,Nat.choose]
  rw [adjusted,p,r]
  have a := radial_sq (5/24) (b*(5/48))
  have c := radial_pos (by norm_num : (0:ℝ) < 5/24) (b*(5/48))
  have pos : 0 < radial (5/24) (b*(5/48)) + (5/24+(1-b)*(5/48)) := by linarith
  have d : 2 < 2*(1-5/24-(1-b)*(5/24-5/48)+radial (5/24) (b*(5/48))) ↔
      0 < (radial (5/24) (b*(5/48)) - (5/24+(1-b)*(5/48))) := by constructor <;> intro t <;> linarith
  rw [d,← mul_lt_mul_iff_left₀ pos,zero_mul]
  constructor <;> intro t <;> nlinarith

open Filter Topology
theorem adjusted_limit (b : ℝ) :
    Tendsto (fun n => adjusted n b) atTop (𝓝 (2*(2+Real.sqrt (1+b^2))/3)) := by
  have d : ContinuousAt (fun x : ℝ × ℝ =>
      2*(1-x.1-(1-b)*(x.1-x.2)+radial x.1 (b*x.2))) (1/3,1/3) := by
    unfold radial; fun_prop
  have k := d.tendsto.comp (first_limit.prodMk_nhds second_limit)
  have h : radial (1/3) (b*(1/3)) = Real.sqrt (1+b^2) / 3 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]; ring
  convert k using 2
  dsimp
  rw [h]
  ring
end

end ClockNetwork.Fresh
