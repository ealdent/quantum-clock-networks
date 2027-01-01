import AffineJetGain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The normalized jet morphism on differentiable matrix-valued curves -/
noncomputable section
namespace ADM.AffineJet
open Polynomial Finset
open scoped ContDiff
set_option maxHeartbeats 800000

variable {S : Type*} [NormedRing S] [NormedAlgebra ℝ S] {m n k : ℕ} {F G U V : ℝ → S}

def jet (m : ℕ) (F : ℝ → S) : S[X] :=
  ∑ i ∈ Finset.range (m+1), monomial i ((i.factorial : ℝ)⁻¹ • iteratedDeriv i F 0)

theorem coeff_jet (F : ℝ → S) (h : n ≤ m) :
    (jet m F).coeff n = (n.factorial : ℝ)⁻¹ • iteratedDeriv n F 0 := by
  simp [jet,finset_sum_coeff,coeff_monomial,Nat.lt_succ_iff,h]

theorem jet_zero (F : ℝ → S) (m : ℕ) : (jet m F).coeff 0 = F 0 := by
  rw [coeff_jet F (Nat.zero_le _)]
  simp

theorem same_jet (F : ℝ → S) (h : n ≤ m) : Same n (jet m F) (jet n F) := by
  intro i hi
  rw [coeff_jet F hi,coeff_jet F (hi.trans h)]

theorem nat_right (n : ℕ) (a : S) : a * (n:S) = (n:ℝ) • a := by
  rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul']

theorem derivative_jet (F : ℝ → S) (m : ℕ) :
    Same m (derivative (jet (m+1) F)) (jet m (deriv F)) := by
  intro n hn
  rw [coeff_derivative,coeff_jet F (Nat.succ_le_succ hn),coeff_jet _ hn,← Nat.cast_succ,
    nat_right,smul_smul,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
  have h : (↑(n+1):ℝ) * ((↑(n+1):ℝ) * (n.factorial:ℝ))⁻¹ = (n.factorial:ℝ)⁻¹ := by
    field_simp
  rw [h]

omit [NormedAlgebra ℝ S] in
theorem same_add {p q a b : S[X]} (h : Same k p a) (e : Same k q b) :
    Same k (p+q) (a+b) := by
  intro i hi
  rw [coeff_add,coeff_add,h _ hi,e _ hi]

theorem jet_add (m : ℕ) (f : ContDiff ℝ m F) (g : ContDiff ℝ m G) :
    Same m (jet m (F+G)) (jet m F + jet m G) := by
  intro i hi
  have t : (i : WithTop ℕ∞) ≤ m := by exact_mod_cast hi
  rw [coeff_jet _ hi,coeff_add,coeff_jet _ hi,coeff_jet _ hi,
    iteratedDeriv_add (f.of_le t).contDiffAt (g.of_le t).contDiffAt,smul_add]

theorem lift_deriv {p q : S[X]} (h : Same k (derivative p) (derivative q))
    (h0 : p.coeff 0 = q.coeff 0) : Same (k+1) p q := by
  rintro (_|n) hn
  · exact h0
  · have e := h n (Nat.le_of_succ_le_succ hn)
    rw [coeff_derivative,coeff_derivative,← Nat.cast_succ,nat_right,nat_right] at e
    exact smul_right_injective S (by positivity : ((n+1:ℕ):ℝ) ≠ 0) e

theorem jet_mul (m : ℕ) (f : ContDiff ℝ m F) (g : ContDiff ℝ m G) :
    Same m (jet m (F*G)) (jet m F * jet m G) := by
  induction m generalizing F G with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi,jet_zero,mul_coeff_zero,jet_zero,jet_zero,Pi.mul_apply]
  | succ m ih =>
    have fm : ContDiff ℝ m F := f.of_le (by exact_mod_cast m.le_succ)
    have gm : ContDiff ℝ m G := g.of_le (by exact_mod_cast m.le_succ)
    rw [Nat.cast_succ] at f g
    obtain ⟨df,_,cf⟩ := contDiff_succ_iff_deriv.mp f
    obtain ⟨dg,_,cg⟩ := contDiff_succ_iff_deriv.mp g
    have e : deriv (F*G) = deriv F * G + F * deriv G :=
      funext fun x => deriv_mul (df x) (dg x)
    apply lift_deriv
    · refine (derivative_jet (F*G) m).trans ?_
      rw [e,derivative_mul]
      refine (jet_add m (cf.mul gm) (fm.mul cg)).trans ?_
      apply same_add
      · exact (ih cf gm).trans (((derivative_jet F m).mul (same_jet G m.le_succ)).symm)
      · exact (ih fm cg).trans (((same_jet F m.le_succ).mul (derivative_jet G m)).symm)
    · rw [jet_zero,mul_coeff_zero,jet_zero,jet_zero,Pi.mul_apply]

#print axioms coeff_jet
#print axioms derivative_jet
#print axioms jet_add
#print axioms jet_mul
end ADM.AffineJet
