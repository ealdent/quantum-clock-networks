import LatticeChartMatrix
import LatticeChartSpace

/-! # A closed TT complement with equivariance on selected parameter pairs -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)

abbrev Relation (E : Type) := E → E → Point → Prop

def Equivariant (η : Relation E) (X : Mat E) :=
  ∀ ⦃s t : E⦄ ⦃u : Point⦄, η s t u → X t = shifted u (X s)

structure Complement (A : Tensor R) : Prop where
  sym : Sym A
  cut : Cut A

structure Aligned (η : Relation E) (X : Mat E) : Prop where
  comp : ∀ s, Complement (X s)
  eqv : Equivariant η X

structure Regular (η : Relation E) (X : Mat E) (r : ℝ) : Prop where
  cost : Mcost X r
  aligned : Aligned η X

variable {η : Relation E} {X Y : Mat E} {r t : ℝ} {A B : Tensor R}

theorem shifted_zero (u : Point) : shifted u 0 = 0 := by
  funext i j
  apply eval_ext
  intro x
  simp only [shifted,eval_translate,Pi.zero_apply,map_zero]

theorem shifted_add (u : Point) (A B : Tensor R) :
    shifted u (A+B) = shifted u A + shifted u B := by
  funext i j
  exact translate_add u _ _

theorem shifted_sub (u : Point) (A B : Tensor R) :
    shifted u (A-B) = shifted u A - shifted u B := by
  funext i j
  exact translate_sub u _ _

theorem Complement.zero : Complement 0 :=
  ⟨fun _ _ => rfl, fun B _ _ _ => by rw [pair_zero,map_zero]⟩

theorem Complement.add (h : Complement A) (k : Complement B) : Complement (A+B) :=
  ⟨sym_plus h.sym k.sym,fun _ h₁ h₂ h₃ => by
    rw [pair_add,map_add,h.cut _ h₁ h₂ h₃,k.cut _ h₁ h₂ h₃,add_zero]⟩

theorem Complement.neg (h : Complement A) : Complement (-A) :=
  ⟨fun i j => congrArg Neg.neg (h.sym i j),fun _ h₁ h₂ h₃ => by
    rw [← neg_one_smul ℝ A,pair_rate,map_smul,h.cut _ h₁ h₂ h₃,smul_zero]⟩

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Complement.sum {ι : Type} {U : ι → Mat E} {m : ι → ℝ}
    (hu : ∀ n s, Complement (U n s)) (hm : Summable m)
    (he : ∀ n s i j x, |eval x (U n s i j)| ≤ m n)
    (hs : ∀ s i j x, HasSum (fun n => eval x (U n s i j)) (eval x (X s i j))) (s : E) :
    Complement (X s) := by
  constructor
  · intro i j
    apply eval_ext
    intro x
    have e := hs s i j x
    simp_rw [show ∀ n, U n s i j = U n s j i from fun n => (hu n s).sym i j] at e
    exact e.unique (hs s j i x)
  · intro B h₁ h₂ h₃
    have e : HasSum (fun n => avg (pair B (U n s))) (avg (pair B (X s))) := by
      simp only [pair,map_sum]
      exact sum_three fun i => sum_three fun l =>
        sum_mean (hs s i l) hm (fun n x => he n s i l x) (B i l)
    simp_rw [fun n => (hu n s).cut B h₁ h₂ h₃] at e
    exact e.unique hasSum_zero

theorem Aligned.zero : Aligned η 0 :=
  ⟨fun _ => Complement.zero,fun _ _ u _ => (shifted_zero u).symm⟩

theorem Aligned.add (h : Aligned η X) (k : Aligned η Y) : Aligned η (X+Y) :=
  ⟨fun s => (h.comp s).add (k.comp s),fun _ _ u he => by
    rw [Pi.add_apply,Pi.add_apply,h.eqv he,k.eqv he,shifted_add]⟩

theorem Aligned.sub (h : Aligned η X) (k : Aligned η Y) : Aligned η (X-Y) :=
  ⟨fun s => by rw [Pi.sub_apply,sub_eq_add_neg]; exact (h.comp s).add (k.comp s).neg,
    fun _ _ u he => by rw [Pi.sub_apply,Pi.sub_apply,h.eqv he,k.eqv he,shifted_sub]⟩

theorem Aligned.partial {U : ℕ → Mat E} (hu : ∀ n, Aligned η (U n)) (n : ℕ) :
    Aligned η (∑ i ∈ Finset.range n, U i) := by
  induction n with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; exact Aligned.zero
  | succ n ih => rw [Finset.sum_range_succ]; exact ih.add (hu n)

theorem Aligned.sum {ι : Type} {U : ι → Mat E} {m : ι → ℝ}
    (hu : ∀ n, Aligned η (U n)) (hm : Summable m)
    (he : ∀ n s i j x, |eval x (U n s i j)| ≤ m n)
    (hs : ∀ s i j x, HasSum (fun n => eval x (U n s i j)) (eval x (X s i j))) :
    Aligned η X := by
  refine ⟨Complement.sum (U := U) (fun n => (hu n).comp) hm he hs,?_⟩
  intro s t u h
  funext i j
  apply eval_ext
  intro x
  have e := hs t i j x
  simp only [fun n => (hu n).eqv h,shifted,eval_translate] at e ⊢
  exact e.unique (hs s i j _)

end

theorem Regular.zero : Regular η 0 0 := ⟨Mcost.zero,Aligned.zero⟩

theorem Regular.add (h : Regular η X r) (k : Regular η Y t) : Regular η (X+Y) (r+t) :=
  ⟨h.cost.add k.cost,h.aligned.add k.aligned⟩

theorem Regular.mono (h : Regular η X r) (he : r ≤ t) : Regular η X t :=
  ⟨h.cost.mono he,h.aligned⟩

theorem Regular.complete {M : ℝ} (_hm : 0 < M) (U : ℕ → (Mat E))
    (hu : ∀ n, Regular η (U n) (M*(1/2:ℝ)^n)) :
    ∃ Z, Regular η Z (2*M) ∧ ∀ n, Regular η (Z - ∑ i ∈ Finset.range n, U i) (2*M*(1/2:ℝ)^n) := by
  have hb : HasSum (fun n : ℕ => M*(1/2:ℝ)^n) (2*M) := by
    convert (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left M
      using 1
    ring
  choose z hz hs using fun i j =>
    cost_sum (X := fun n s => U n s i j) (fun n => (hu n).cost i j) hb
  let Z : (Mat E) := fun s i j => z i j s
  have hg : Aligned η Z := Aligned.sum (U := U) (fun n => (hu n).aligned) hb.summable
    (fun n s i j x => ((hu n).cost i j).eval s x) (fun s i j x => hs i j s x)
  refine ⟨Z,⟨hz,hg⟩,fun n => ⟨?_,?_⟩⟩
  · intro i j
    have ht : HasSum (fun k : ℕ => M*(1/2:ℝ)^(k+n)) (2*M*(1/2:ℝ)^n) := by
      simpa only [pow_add,mul_assoc] using hb.mul_right ((1/2:ℝ)^n)
    obtain ⟨Y,hY,hk⟩ := cost_sum (X := fun k s => U (k+n) s i j)
      (fun k => (hu (k+n)).cost i j) ht
    have e : (fun s => (Z - ∑ k ∈ Finset.range n, U k) s i j) = Y := by
      funext s
      apply eval_ext
      intro x
      simp only [Pi.sub_apply,Finset.sum_apply,map_sub,map_sum]
      exact ((hasSum_nat_add_iff' n).mpr (hs i j s x)).unique (hk s x)
    rw [e]
    exact hY
  · exact hg.sub (Aligned.partial (fun k => (hu k).aligned) n)

#print axioms Aligned.sum
#print axioms Regular.complete
end ADM.Quantum.LatticeChart
