import QuantumMomentEuler
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exact jets of the unnormalised coherent overlap -/
noncomputable section
namespace ADM.Quantum.Bargmann
open scoped ContDiff ComplexConjugate

variable {ι : Type} [Fintype ι]

/-- The diagonal coherent kernel of the identity, before any occupation cutoff. -/
def coherentUnit (x : Phase ι) : ℂ :=
  ↑(Real.exp (∑ i, Complex.normSq (x.2 i)))

private def exponent (x : Phase ι) : ℂ := ∑ i, monoPair {i} {i} x

private theorem exponent_smooth : ContDiff ℝ ∞ (exponent (ι := ι)) :=
  ContDiff.sum fun i _ => monoPair_smooth {i} {i}

private theorem coherentUnit_eq :
    coherentUnit (ι := ι) = fun x => Complex.exp (exponent x) := by
  funext x
  simp [coherentUnit, Complex.ofReal_exp, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, exponent, monoPair, mono]

theorem coherentUnit_smooth : ContDiff ℝ ∞ (coherentUnit (ι := ι)) := by
  rw [coherentUnit_eq]
  exact exponent_smooth.cexp

variable [DecidableEq ι]

private theorem D_exponent (i : ι) (b : Bool) (x : Phase ι) :
    D (i,b) exponent x = jetCoord (i,!b) x := by
  have e := jet_finset_sum [(i,b)] (x := x) Finset.univ
    (fun j => monoPair {j} {j}) (fun j _ => (monoPair_smooth {j} {j}).contDiffAt.of_le
      (by simp))
  change D (i,b) exponent x = ∑ j, D (i,b) (monoPair {j} {j}) x at e
  rw [e, Finset.sum_eq_single i]
  · cases b <;> simp [D_monoPair,jetCoord,monoPair,mono]
  · intro j _ h
    cases b <;> simp [D_monoPair,Ne.symm h]
  · simp

theorem D_coherentUnit (i : ι) (b : Bool) :
    D (i,b) coherentUnit = fun x => jetCoord (i,!b) x * coherentUnit x := by
  funext x
  rw [← D_exponent, coherentUnit_eq]
  have h := (exponent_smooth.differentiable (by simp) x).hasFDerivAt.cexp
  rw [D, h.fderiv]
  simp only [D, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Both Euler operators give the same symbol. At the origin their jets
count outgoing and incoming occurrences, respectively. -/
theorem euler_coherentUnit (i : ι) (b : Bool) :
    euler (i,b) coherentUnit = fun x => (Complex.normSq (x.2 i) : ℂ) * coherentUnit x := by
  funext x
  rw [euler, D_coherentUnit, Complex.normSq_eq_conj_mul_self]
  cases b <;> simp [jetCoord] <;> ring

theorem jet_coherentUnit_balance (w : List (Label ι)) (s : ℝ)
    (hne : jet w coherentUnit (origin s) ≠ 0) : wordOcc true w = wordOcc false w := by
  apply Multiset.ext.mpr
  intro i
  have h := jet_euler (i,true) w s coherentUnit_smooth
  rw [euler_coherentUnit, ← euler_coherentUnit i false,
    jet_euler _ _ _ coherentUnit_smooth] at h
  exact_mod_cast mul_right_cancel₀ hne h.symm

private theorem D_mixed_coherentUnit (i : ι) :
    D (i,false) (D (i,true) coherentUnit) =
      fun x => coherentUnit x + euler (i,false) coherentUnit x := by
  rw [D_coherentUnit i true]
  funext x
  rw [D_product _ ((jetCoord_smooth _).differentiable (by simp) x)
    (coherentUnit_smooth.differentiable (by simp) x), D_jetCoord]
  simp [euler]

theorem jet_coherentUnit_diag (μ : Multiset ι) (s : ℝ) :
    jet (labels μ μ) coherentUnit (origin s) = (weight μ : ℂ) ^ 2 := by
  induction μ using Multiset.induction_on with
  | empty => simp [labels,coherentUnit,origin]
  | cons i μ ih =>
    have hp : (labels μ μ ++ [(i,false),(i,true)]).Perm
        (labels (i ::ₘ μ) (i ::ₘ μ)) := by
      have he : μ + {i} = i ::ₘ μ := by rw [add_comm, Multiset.singleton_add]
      simpa [wordOcc_append, wordOcc_cons, he] using
        perm_labels_wordOcc (labels μ μ ++ [(i,false),(i,true)])
    rw [← jet_perm hp coherentUnit_smooth.contDiffAt, jet_append, jet_cons, jet_cons,
      jet_nil, D_mixed_coherentUnit, jet_add _ coherentUnit_smooth.contDiffAt
        (euler_smooth _ coherentUnit_smooth).contDiffAt,
      jet_euler _ _ _ coherentUnit_smooth, ih, weight_sq_cons]
    simp only [wordOcc_labels, Bool.false_eq_true, ↓reduceIte]
    ring

/-- Exact overlap jet for any ordering of derivatives and arbitrary multiplicities. -/
theorem jet_coherentUnit (w : List (Label ι)) (s : ℝ) :
    jet w coherentUnit (origin s) =
      if wordOcc true w = wordOcc false w then (weight (wordOcc true w) : ℂ) ^ 2 else 0 := by
  split
  · next he =>
    rw [jet_perm (perm_labels_wordOcc w) coherentUnit_smooth.contDiffAt, ← he,
      jet_coherentUnit_diag]
  · next he =>
    exact by_contra fun hn => he (jet_coherentUnit_balance w s hn)

theorem entry_coherentUnit (μ ν : Multiset ι) (s : ℝ) :
    entry coherentUnit s μ ν = if μ = ν then 1 else 0 := by
  rw [entry, jet_coherentUnit]
  simp only [wordOcc_labels, Bool.false_eq_true, ↓reduceIte]
  split
  · next he =>
    subst ν
    rw [sq, div_self (weight_pair_ne_zero μ μ)]
  · exact zero_div _

#print axioms D_coherentUnit
#print axioms euler_coherentUnit
#print axioms jet_coherentUnit_balance
#print axioms jet_coherentUnit_diag
#print axioms jet_coherentUnit
#print axioms entry_coherentUnit
end ADM.Quantum.Bargmann
