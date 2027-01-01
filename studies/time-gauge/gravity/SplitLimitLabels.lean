import SplitLimitExtract

/-!
Real test configurations also determine a complex polynomial supplied in
another coordinate system. The inverse substitution only has to be checked
on the variables. This covers independent complex oscillator labels.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

namespace Labels
open MvPolynomial

variable {σ τ : Type}

def liftReal (p : MvPolynomial σ ℝ) : MvPolynomial σ ℂ := MvPolynomial.map Complex.ofRealHom p

def onReal (z : σ → ℝ) (i : σ) : ℂ := z i

theorem eval_lift (z : σ → ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval (onReal z) (liftReal p) = (MvPolynomial.eval z p : ℂ) := by
  unfold liftReal
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add _ _ h k => simp only [map_add, h, k, Complex.ofReal_add]
  | mul_X _ j h => simp only [map_mul, h, map_X, eval_X, Complex.ofReal_mul, onReal]

private theorem split (p : MvPolynomial σ ℂ) :
    ∃ a b : MvPolynomial σ ℝ, p = liftReal a + C Complex.I * liftReal b := by
  unfold liftReal
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨C r.re, C r.im, ?_⟩
    rw [map_C, map_C, ← map_mul, ← map_add]
    exact congrArg C (by
      change r = (r.re : ℂ) + Complex.I * (r.im : ℂ)
      rw [mul_comm, Complex.re_add_im])
  | add _ _ h k =>
    obtain ⟨a,b,ha⟩ := h
    obtain ⟨c,d,hc⟩ := k
    refine ⟨a+c,b+d,?_⟩
    rw [ha,hc,map_add (MvPolynomial.map Complex.ofRealHom),map_add (MvPolynomial.map Complex.ofRealHom)]
    ring
  | mul_X _ i h =>
    obtain ⟨a,b,ha⟩ := h
    refine ⟨a*X i,b*X i,?_⟩
    rw [ha,map_mul (MvPolynomial.map Complex.ofRealHom),map_mul (MvPolynomial.map Complex.ofRealHom),map_X]
    ring

theorem complex_ext {p q : MvPolynomial σ ℂ}
    (h : ∀ z : σ → ℝ, MvPolynomial.eval (onReal z) p = MvPolynomial.eval (onReal z) q) :
    p = q := by
  obtain ⟨a,b,he⟩ := split (p-q)
  have hz (z : σ → ℝ) :
      (MvPolynomial.eval z a : ℂ) + Complex.I * (MvPolynomial.eval z b : ℂ) = 0 := by
    have hh : MvPolynomial.eval (onReal z) (p-q) = 0 := by rw [map_sub, h, sub_self]
    rwa [he, map_add, map_mul, eval_C, eval_lift, eval_lift] at hh
  have ha : a = 0 := real_poly_ext fun z => by simpa using congrArg Complex.re (hz z)
  have hb : b = 0 := real_poly_ext fun z => by simpa using congrArg Complex.im (hz z)
  apply sub_eq_zero.mp
  simp [he, ha, hb, liftReal]

def subst (A : τ → MvPolynomial σ ℂ) : MvPolynomial τ ℂ →+* MvPolynomial σ ℂ :=
  eval₂Hom C A

theorem subst_C (A : τ → MvPolynomial σ ℂ) (c : ℂ) : subst A (C c) = C c :=
  eval₂Hom_C _ _ _

theorem subst_X (A : τ → MvPolynomial σ ℂ) (i : τ) : subst A (X i) = A i :=
  eval₂Hom_X' _ _ _

theorem eval_subst (A : τ → MvPolynomial σ ℂ) (z : σ → ℂ) (p : MvPolynomial τ ℂ) :
    MvPolynomial.eval z (subst A p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (A i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [subst_C, eval_C, eval_C]
  | add _ _ h k => rw [map_add, map_add, map_add, h, k]
  | mul_X _ _ h => rw [map_mul, map_mul, map_mul, h, subst_X, eval_X]

theorem subst_lift (B : σ → MvPolynomial τ ℂ) (p : MvPolynomial σ ℝ) :
    subst B (liftReal p) = aeval B p := by
  unfold liftReal
  induction p using MvPolynomial.induction_on with
  | C r => rw [map_C, subst_C, aeval_C]; rfl
  | add _ _ h k => simp only [map_add, h, k]
  | mul_X _ _ h => simp only [map_mul, map_X, subst_X, h, aeval_X]

theorem recover {A : τ → MvPolynomial σ ℂ} {B : σ → MvPolynomial τ ℂ}
    (h : ∀ i, subst B (A i) = X i) (p : MvPolynomial τ ℂ) :
    subst B (subst A p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [subst_C, subst_C]
  | add _ _ h k => simp only [map_add, h, k]
  | mul_X _ _ k => simp only [map_mul, subst_X, h, k]

theorem identify {A : τ → MvPolynomial σ ℂ} {B : σ → MvPolynomial τ ℂ}
    (h : ∀ i, subst B (A i) = X i) {p : MvPolynomial τ ℂ} {q : MvPolynomial σ ℝ}
    (he : ∀ z, MvPolynomial.eval (fun i => MvPolynomial.eval (onReal z) (A i)) p =
      (MvPolynomial.eval z q : ℂ)) : p = aeval B q := by
  have hp : subst A p = liftReal q := complex_ext fun z => by
    rw [eval_subst, eval_lift, he]
  exact (recover h p).symm.trans ((congrArg (subst B) hp).trans (subst_lift B q))

#print axioms eval_lift
#print axioms complex_ext
#print axioms subst_C
#print axioms subst_X
#print axioms eval_subst
#print axioms subst_lift
#print axioms recover
#print axioms identify

end Labels

end ADM.SplitLimit
