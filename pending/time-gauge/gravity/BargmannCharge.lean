import BargmannSelection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Phase charges and finite occupation counts -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

def phase (μ : ι → ℝ) (t : ℝ) (i : ι) : ℂ := Complex.exp (↑(t * μ i) * Complex.I)

def charge (μ : ι → ℝ) (w : List (Label ι)) : ℝ :=
  (w.map fun l => if l.2 then -μ l.1 else μ l.1).sum

theorem phase_norm (μ : ι → ℝ) (t : ℝ) (i : ι) : ‖phase μ t i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem charge_append (μ : ι → ℝ) (v w : List (Label ι)) :
    charge μ (v ++ w) = charge μ v + charge μ w := by simp [charge]

theorem charge_cons (μ : ι → ℝ) (l : Label ι) (w : List (Label ι)) :
    charge μ (l :: w) = (if l.2 then -μ l.1 else μ l.1) + charge μ w := rfl

theorem char_phase (μ : ι → ℝ) (w : List (Label ι)) (t : ℝ) :
    char (phase μ t) w = Complex.exp (↑(t * charge μ w) * Complex.I) := by
  induction w with
  | nil => simp [charge]
  | cons l w ih =>
    rw [char_cons,ih,charge_cons,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    congr 1
    split
    · rw [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
        mul_neg,mul_neg,Complex.ofReal_neg,neg_mul]
    · rfl

theorem nontrivial_phase {μ : ι → ℝ} {w : List (Label ι)} (h : charge μ w ≠ 0) :
    char (phase μ (Real.pi / charge μ w)) w ≠ 1 := by
  rw [char_phase,div_mul_cancel₀ _ h,Complex.exp_pi_mul_I]
  norm_num

variable [DecidableEq ι]

theorem charge_single (w : List (Label ι)) (i : ι) :
    charge (fun j => if i = j then 1 else 0) w =
    (w.count (i,false):ℝ) - (w.count (i,true):ℝ) := by
  induction w with
  | nil => simp [charge]
  | cons l w ih =>
    rw [charge_cons,ih]
    rcases l with ⟨j,b⟩
    by_cases he : i = j
    · subst j
      cases b <;> simp <;> ring
    · cases b <;> simp [he,Ne.symm he]

variable [Fintype ι]

theorem char_counts (a : ι → ℂ) (w : List (Label ι)) :
    char a w = ∏ i, (conj (a i))^(w.count (i,true)) * (a i)^(w.count (i,false)) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [char_cons,ih]
    let b := if l.2 then conj (a l.1) else a l.1
    have eq : b = ∏ i, if l.1 = i then b else 1 := by simp
    change b * _ = _
    conv_lhs => lhs; rw [eq]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases l with ⟨j,r⟩
    by_cases he : j = i
    · subst i
      cases r <;> simp [b,pow_succ] <;> ring
    · cases r <;> simp [he]

theorem charge_counts (μ : ι → ℝ) (w : List (Label ι)) :
    charge μ w =
      ∑ i, μ i * ((w.count (i,false):ℝ) - (w.count (i,true):ℝ)) := by
  simp_rw [← charge_single]
  induction w with
  | nil => simp [charge]
  | cons l w ih =>
    simp only [charge_cons,mul_add,Finset.sum_add_distrib,ih]
    congr 1
    rcases l with ⟨j,b⟩
    cases b <;> simp [mul_ite,Finset.sum_neg_distrib]

variable {μ : ι → ℝ} {w : List (Label ι)} {s : ℝ} {f : Phase ι → ℂ}

theorem charge_selection (hf : ContDiffAt ℝ ∞ f (origin s))
    (hinv : ∀ t, f ∘ twist (phase μ t) =ᶠ[𝓝 (origin s)] f)
    (hne : charge μ w ≠ 0) : jet w f (origin s) = 0 :=
  selection hf (hinv _) (nontrivial_phase hne)

theorem balanced (hf : ContDiffAt ℝ ∞ f (origin s))
    (hinv : ∀ a : ι → ℂ, (∀ i, ‖a i‖ = 1) → f ∘ twist a =ᶠ[𝓝 (origin s)] f)
    (hnz : jet w f (origin s) ≠ 0) (i : ι) : w.count (i,true) = w.count (i,false) := by
  let ν : ι → ℝ := fun j => if i = j then 1 else 0
  have he : charge ν w = 0 := by
    by_contra he
    exact hnz (charge_selection hf (fun t => hinv _ (phase_norm ν t)) he)
  rw [charge_single,sub_eq_zero] at he
  exact_mod_cast he.symm

#print axioms char_counts
#print axioms charge_counts
#print axioms charge_selection
#print axioms balanced
end ADM.Quantum.Bargmann
