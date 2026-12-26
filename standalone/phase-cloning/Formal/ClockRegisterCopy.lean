import Formal.ClockReferenceTest

/-!
The classical mixture of matching time states reproduces the
full conditional density matrix of the second bank. An invariant
binary projection detects the difference with sharp probability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X)

def lottery (i : ZMod d) : X × X → ℂ := amp d • (togetherFamily A B).vec i

omit [NeZero d] in
theorem product_lottery (i : ZMod d) :
    ∃ u v, lottery A B i = pairWave u v := by
  refine ⟨amp d • A.vec i,B.vec i,?_⟩
  funext z
  exact (mul_assoc ..).symm

theorem lottery_unit : ∑ i, weight (lottery A B i) = 1 := by
  have h (i : ZMod d) : weight (lottery A B i) = 1/(d:ℝ) := by
    apply Complex.ofReal_injective
    rw [← dot_self]
    let v := (togetherFamily A B).vec i
    change dot (fun x => amp d * v x) (fun x => amp d * v x) = _
    have e : dot v v = 1 := by unfold v; rw [Family.orth,if_pos rfl]
    rw [scaled_dot,← dual,scaled_dot,e,map_mul,map_one,amp_real,mul_one,amp_norm,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  simp only [h,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast NeZero.ne d)

theorem copied_column (i : ZMod d) (y : X) :
    (fun x => lottery A B i (x,y)) =
      expand A.vec (fun k => if i = k then amp d * B.vec k y else 0) := by
  funext x
  simp [expand,lottery,togetherFamily,pairWave]
  ring

theorem lottery_read (t : ZMod d) (x y : X) :
    ∑ i, A.detector.post t (Function.curry (lottery A B i)) x y =
      A.detector.post t (Function.curry (shared A B)) x y := by
  rw [post_matrix]
  have h (i : ZMod d) : A.detector.post t (Function.curry (lottery A B i)) x y =
      if i = t then 1/(d:ℂ)*projector (B.vec t) (B.vec t) x y else 0 := by
    change A.detector.effect t (fun z => lottery A B i (z,y))
      (fun z => lottery A B i (z,x)) = _
    rw [copied_column,copied_column,A.reads_expansion]
    by_cases p : i = t
    · simp only [if_pos p,map_mul,amp_real,← amp_norm,projector]; ring
    simp [p]
  simp [h]

theorem lottery_test :
    ∑ i, projectTest (shared A B) (lottery A B i) = 1/(d:ℝ) := by
  have h (i : ZMod d) :
      dot (shared A B) (lottery A B i) = amp d * amp d := by
    change dot _ (fun x => amp d*((togetherFamily A B).vec i) x) = _
    rw [scaled_dot,← dual,shared,Family.component,amp_real]
  have a : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [projectTest,h,map_mul,amp_unit,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
theorem imitation_test (h : SymmetricOp G) :
    let w := prepared P d
    let c := lottery (readA P d) (readB P d)
    (∀ i, ∃ u v, c i = pairWave u v) ∧ (∑ i, weight (c i)) = 1 ∧
    (∀ t x y, (∑ i, (readA P d).detector.post t (Function.curry (c i)) x y) =
      (readA P d).detector.post t (Function.curry w) x y) ∧
    Invariant (independentOp (copies G (Slots d))) (verify w (shared_unit _ _)) ∧
    projectTest w w = 1 ∧ (∑ i, projectTest w (c i)) = 1/(d:ℝ) := by
  have eq : shared (readA P d) (readB P d) = prepared P d := time_decomposition _ _
  refine ⟨product_lottery _ _,lottery_unit _ _,fun t x y => ?_,
    commutes _ _ _ (pair_sym _ (copies_sym _ h)) _ (sharp P),?_,?_⟩
  · rw [lottery_read,eq]
  · rw [projectTest,dot_self,prepared,shared_unit,Complex.ofReal_one,map_one]
  rw [← eq]
  exact lottery_test _ _

end ClockNetwork.Register
