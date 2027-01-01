import JetStatesFinite

/-! # Degree of a normal-word matrix element as a polynomial in the variance -/
noncomputable section
namespace ADM.Quantum.JetStates.Cloud
open TorusSpace hiding field
open JetWard HalfFock HalfFock.Moments HalfFock.Variance MeasureTheory Polynomial
open scoped NNReal InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1250000

theorem rescale_mon (a : ℝ) (xs : List R) :
    rescale a (mon xs) = (a:ℂ)^xs.length • mon xs := by
  induction xs with
  | nil => rw [mon,List.length_nil,pow_zero,one_smul,map_one]
  | cons f xs ih =>
    rw [mon,map_mul,rescale_field,ih,smul_mul_assoc,mul_comm (field f),smul_mul_assoc,
      mul_comm (mon xs),smul_smul,
      List.length_cons,pow_succ']

theorem degree_mon (xs : List R) : (poly (mon xs)).natDegree * 2 ≤ xs.length := by
  have he : (poly (mon xs)).comp (X^2) = X^xs.length * C (expect (mon xs)) := by
    apply square_ext
    intro a
    rw [eval_comp,eval_pow,eval_X,← Complex.ofReal_pow a 2,poly_eval,moment_apply,
      rescale_mon,map_smul,smul_eq_mul,eval_mul,eval_pow,eval_X,eval_C]
  have h : (X^xs.length * C (expect (mon xs))).natDegree ≤
      (X^xs.length:ℂ[X]).natDegree + (C (expect (mon xs))).natDegree := natDegree_mul_le
  rw [← he,natDegree_comp,natDegree_X_pow,natDegree_X_pow,natDegree_C,add_zero] at h
  exact h

theorem adj_mon (xs : List R) : adj (mon xs) = mon xs := by
  induction xs with
  | nil => rw [mon,← lit_one,adj_lit,map_one]
  | cons f xs ih => rw [mon,adj_mul,adj_field,ih]

theorem mon_append (xs ys : List R) : mon (xs++ys) = mon xs * mon ys := by
  induction xs with
  | nil => rw [List.nil_append,mon,one_mul]
  | cons f xs ih => rw [List.cons_append,mon,ih,mon,mul_assoc]

variable {u : Interaction} {Λ : ℝ}

def test (p q : Cyclic u Λ) : ℂ[X] := poly (adj (symbol u Λ p) * symbol u Λ q)

theorem test_degree (u : Interaction) (Λ : ℝ) (fs gs : List R) :
    (test (cyclicWord u Λ fs) (cyclicWord u Λ gs)).natDegree * 2 ≤
      fs.length + gs.length := by
  rw [test,symbol_word,symbol_word,adj_mon,← mon_append,← List.length_append]
  exact degree_mon _

def gram (xs : List ℝ≥0) (p q : Cyclic u Λ) :=
  ⟪realize u Λ (allMoments xs) p,realize u Λ (allMoments xs) q⟫_ℂ

theorem gram_eq (xs : List ℝ≥0) (p q : Cyclic u Λ) :
    gram xs p q = average (allMoments xs) (test p q) :=
  (represents_iff (allMoments xs)).mp (realize_represents u Λ _) p q

#print axioms degree_mon
#print axioms test_degree
#print axioms gram_eq
end ADM.Quantum.JetStates.Cloud
