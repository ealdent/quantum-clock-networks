import SignalInfo.Sharp.Prior
import SignalInfo.Sharp.Test
import SignalInfo.Sharp.Variational

/-! Two independent draws. The denominator is the probability of different
labels. The numerator uses root fidelity. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.Extension SignalRead.GMT SignalInfo SignalLab Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} [NeZero n] {a b : ℝ}

variable {p : Fin n → ℝ} {E : Type} [Fintype E] [DecidableEq E]

def conditionalRoot (p : Fin n → ℝ) (R : Ensemble n E) := cross p R / (1 - collision p)

theorem collisionMin (sp : ∑ i, p i = 1) : 1/(n:ℝ) ≤ collision p := by
  have e := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (p i - 1 / (n:ℝ)))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sp,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have d : (n:ℝ) * (1 / n)^2 = 1 / n := by field_simp [cardPos.ne']
  rw [d] at e
  unfold collision
  linarith

theorem uniformCollision : collision (uniform n) = 1/(n:ℝ) := by
  simp [collision,uniform]
  field_simp [cardPos.ne']

omit [NeZero n] in
theorem unequalMass (sp : ∑ i, p i = 1) :
    (∑ i, ∑ j, if i = j then 0 else p i * p j) = 1 - collision p := by
  have e : (∑ i, ∑ j, p i * p j) = 1 := by simp_rw [← mul_sum,sp,mul_one,sp]
  rw [eq_sub_iff_add_eq,← e,collision,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rhs; rw [sq,← Fintype.sum_ite_eq i (fun j => p i * p j)]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

omit [NeZero n] in
theorem jointRange (R : Ensemble n E) (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) :
    0 ≤ cross p R ∧ collision p + cross p R ≤ 1 := by
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => ?_,?_⟩
  · split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (hp i) (hp j)) (root_ge _ _)
  rw [add_comm,← le_sub_iff_add_le,← unequalMass sp]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  exact mul_le_of_le_one_right (mul_nonneg (hp i) (hp j))
    (root_le (R.ps i) (R.ps j) (R.tr i) (R.tr j))

omit [NeZero n] in
theorem commonIdem (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) :
    commonGram p * commonGram p = commonGram p := by
  ext i j
  simp only [commonGram,Matrix.mul_apply,of_apply,Real.sqrt_mul (hp _).le]
  calc
    _ = ∑ k, p k * (Real.sqrt (p i) * Real.sqrt (p j)) := by
      refine sum_congr rfl fun k _ => ?_
      conv_rhs => lhs; rw [← Real.mul_self_sqrt (hp k).le]
      ring
    _ = _ := by rw [← sum_mul,sp,one_mul]

omit [NeZero n] in
theorem jointTest {G : RMat (Fin n)} (g : G ∈ Feasible p 0) (hp : ∀ i, 0 < p i)
    (R : Ensemble n E) (floor : ∀ i j, Real.sqrt (p i*p j) * root (R.state i) (R.state j) ≤ G i j) :
    collision p + cross p R ≤ (G * commonGram p).trace := by
  rw [collision,cross,← sum_add_distrib,Matrix.trace]
  refine sum_le_sum fun i _ => ?_
  conv_lhs => lhs; rw [← Fintype.sum_ite_eq i (fun _ => p i ^ 2)]
  rw [← sum_add_distrib,diag_apply,Matrix.mul_apply]
  refine sum_le_sum fun j _ => ?_
  by_cases e : i = j
  · subst j
    simp [g.2.1,commonGram,Real.sqrt_mul_self (hp i).le,sq]
  rw [if_neg e,zero_add,if_neg e,commonGram,of_apply,mul_comm (p j)]
  have w := mul_le_mul_of_nonneg_right (floor i j) (Real.sqrt_nonneg (p i*p j))
  rwa [mul_right_comm,Real.mul_self_sqrt (mul_pos (hp i) (hp j)).le] at w

/-- Forward form. This also covers priors concentrated on one label. -/
theorem informationBound [Nonempty E] (hn : 2 ≤ n) (R : Ensemble n E)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) :
    chi₀ R hp ≤ h n (collision p + cross p R) := by
  apply priorLimit R hp sp
  intro q hq sq
  obtain ⟨G,g,le,f⟩ := dominatingGram hq sq R
  have r := jointRange R (fun i => (hq i).le) sq
  have pg := (commonEndpoint hq sq).1
  have e : ∑ i, 1 * commonGram q i i = 1 := by simp [pg.2.1,sq]
  have w := projectionEntropy hn g.1 (tr_one sq g) pg.1.isHermitian (commonIdem hq sq)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ z => (one_ne_zero z).elim) one_pos
    (by simp) e ⟨(collisionMin sq).trans (le_add_of_nonneg_right r.1),r.2⟩ (jointTest g hq R f)
  exact le.trans (by simpa using w)

/-- At χ ≥ h_n(a) the collision-corrected upper bound implies the universal
one. Conditioning is defined precisely when the collision probability is < 1. -/
theorem conditionalBound [Nonempty E] (hn : 2 ≤ n) (R : Ensemble n E)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (diff : collision p < 1)
    (ha : a ∈ Set.Icc (1/(n:ℝ)) 1) (level : h n a ≤ chi₀ R hp) :
    collision p + cross p R ≤ a ∧
    conditionalRoot p R ≤ (a - collision p) / (1 - collision p) ∧
    (a - collision p) / (1 - collision p) ≤ overlapAt n a := by
  obtain ⟨c,d⟩ := jointRange R hp sp
  have m := collisionMin sp
  have le : collision p + cross p R ≤ a := by
    by_contra! u
    exact ((curveStrict hn) ha ⟨m.trans (le_add_of_nonneg_right c),d⟩ u).not_ge
      (level.trans (informationBound hn R hp sp))
  refine ⟨le,div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr diff.le),?_⟩
  rw [overlapAt,div_le_div_iff₀ (sub_pos.mpr diff) (sub_pos.mpr (size hn))]
  have z := (div_le_iff₀ cardPos).mp m
  nlinarith only [mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr ha.2)]

/-- A real pure witness in dimension n with constant off-diagonal overlaps. -/
theorem conditionalWitness (hn : 2 ≤ n) (ha : a ∈ Set.Icc (1/(n:ℝ)) 1) :
    ∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i k, (x i k).im = 0) ∧
      (pureSignals u).chi uniformPos = h n a ∧
      (∀ i j, i ≠ j → root ((pureSignals u).state i) ((pureSignals u).state j) = overlapAt n a) ∧
      conditionalRoot (uniform n) (pureSignals u) = overlapAt n a := by
  have r := overlapRange hn ha
  obtain ⟨x,u,re,_,e,f⟩ := realizeNonnegative uniformPos uniformSum
    (completeClosed (n:=n) r).1
  have t : (1+((n:ℝ)-1)*overlapAt n a)/n = a := by
    rw [overlapAt,mul_div_cancel₀ _ (sub_pos.mpr (size hn)).ne',add_sub_cancel,
      mul_div_cancel_left₀ _ cardPos.ne']
  have o (i j : Fin n) (ne : i ≠ j) :
      root ((pureSignals u).state i) ((pureSignals u).state j) = overlapAt n a := by
    rw [f,completeEntries,if_neg ne,uniform,uniform,Real.sqrt_mul_self (by positivity)]
    field_simp [cardPos.ne']
  refine ⟨x,u,re,by rw [e,completeCurve hn r,t],o,?_⟩
  have d : 0 < 1 - collision (uniform n) := by
    rw [uniformCollision]
    exact sub_pos.mpr (leftLt hn)
  rw [conditionalRoot,div_eq_iff d.ne',← unequalMass uniformSum,cross,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases ij : i = j
  · simp [ij]
  rw [if_neg ij,if_neg ij,o i j ij,mul_comm]

/-- The same maximum for the uniform prior and for a freely chosen prior.
The witness has exactly the specified information, including 0 and log n. -/
theorem conditionalMaximum (hn : 2 ≤ n) {S : ℝ} (lo : 0 ≤ S) (hi : S ≤ Real.log n) :
    ∃ a ∈ Set.Icc (1/(n:ℝ)) 1, h n a = S ∧
      (∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i k, (x i k).im = 0) ∧
        (pureSignals u).chi uniformPos = S ∧ collision (uniform n) < 1 ∧
        conditionalRoot (uniform n) (pureSignals u) = overlapAt n a) ∧
      ∀ (F : Type) [Fintype F] [DecidableEq F] [Nonempty F] (R : Ensemble n F)
        (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i), ∑ i, p i = 1 → collision p < 1 →
          S ≤ chi₀ R hp → conditionalRoot p R ≤ overlapAt n a := by
  obtain ⟨a,⟨ha,e⟩,_⟩ := curveInverse hn lo hi
  obtain ⟨x,u,r,t,_,w⟩ := conditionalWitness hn ha
  refine ⟨a,ha,e,⟨x,u,r,t.trans e,uniformCollision.trans_lt (leftLt hn),w⟩,?_⟩
  intro F _ _ _ R p hp sp diff level
  obtain ⟨_,b,c⟩ := conditionalBound hn R hp sp diff ha (e.trans_le level)
  exact b.trans c

end SignalRead.Sharp
