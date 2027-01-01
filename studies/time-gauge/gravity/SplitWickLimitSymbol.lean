import SplitWickLimitRead
import SplitWickLimitReal

/-! # Classical input polynomials on a fixed finite set of external waves -/
noncomputable section
namespace ADM.SplitWick.Wave
open Grid MvPolynomial
set_option maxHeartbeats 700000
variable {α β κ I : Type}

/-- Classical lattice sum on numerical site values. Coefficients may be complex. -/
def value (J : Finset I) (d : I → ℂ) (l : I → List (Label α κ))
    (q : Label α κ → ℝ) : ℂ :=
  ∑ i ∈ J, d i * (((l i).map q).prod : ℝ)

/-- Substitute two independent sets of creation and annihilation variables. -/
def substitute (s : ℝ) (T : Finset β) :
    MvPolynomial (Label (↥T) κ) ℂ →ₐ[ℂ] BiPoly (β × κ) :=
  aeval (fun a => symbol s ((a.1:β),a.2))

namespace Frame
variable [DecidableEq α] (F : Frame α β) (T : Finset β)

/-- Sample real Fourier coefficients q and p at a lattice site. -/
def samples (q : Label (↥T) κ → ℝ) (a : Label α κ) : ℝ :=
  ∑ k : T, F.E a.1 k * q (k,a.2)

def input (a : Label α κ) : MvPolynomial (Label (↥T) κ) ℂ :=
  ∑ k : T, (F.E a.1 k:ℂ) • X (k,a.2)

def mon (l : List (Label α κ)) : MvPolynomial (Label (↥T) κ) ℂ :=
  (l.map (F.input T)).prod

def classicalSum (J : Finset I) (d : I → ℂ) (l : I → List (Label α κ)) :
    MvPolynomial (Label (↥T) κ) ℂ :=
  ∑ i ∈ J, d i • F.mon T (l i)

theorem degree_mon (l : List (Label α κ)) : (F.mon T l).totalDegree ≤ l.length := by
  induction l with
  | nil => simp [mon]
  | cons a l ih =>
    have h : (F.input T a).totalDegree ≤ 1 := by
      apply totalDegree_finsetSum_le
      intro k _
      exact (totalDegree_smul_le _ _).trans (totalDegree_X _).le
    rw [mon,List.map_cons,List.prod_cons,List.length_cons,Nat.add_comm]
    exact (totalDegree_mul _ _).trans (add_le_add h ih)

theorem degree (J : Finset I) (d : I → ℂ) (l : I → List (Label α κ))
    (D : ℕ) (h : ∀ i ∈ J, (l i).length ≤ D) :
    (F.classicalSum T J d l).totalDegree ≤ D := by
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_smul_le _ _).trans ((F.degree_mon T _).trans (h i hi))

theorem sample_input (q : Label (↥T) κ → ℝ) (a : Label α κ) :
    realValue q (F.input T a) = (F.samples T q a:ℂ) := by
  change aeval (R:=ℂ) (fun i => (q i:ℂ)) _ = _
  simp only [input,samples,map_sum,map_smul,aeval_X,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul]

theorem sample_mon (q : Label (↥T) κ → ℝ) (l : List (Label α κ)) :
    realValue q (F.mon T l) = ((l.map (F.samples T q)).prod : ℝ) := by
  induction l with
  | nil => simp [mon,realValue]
  | cons a l ih =>
    have he : F.mon T (a::l) = F.input T a * F.mon T l := by simp [mon]
    rw [he,List.map_cons,List.prod_cons,Complex.ofReal_mul,←F.sample_input T q a,←ih]
    exact map_mul _ _ _

theorem sample_sum (J : Finset I) (d : I → ℂ) (l : I → List (Label α κ))
    (q : Label (↥T) κ → ℝ) :
    realValue q (F.classicalSum T J d l) = value J d l (F.samples T q) := by
  change aeval (R:=ℂ) (fun i => (q i:ℂ)) _ = _
  rw [classicalSum,value,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,←F.sample_mon]
  rfl

theorem substitute_input (a : Label α κ) :
    substitute F.s T (F.input T a) = F.line T a := by
  simp only [substitute,input,map_sum,map_smul,aeval_X]
  exact Finset.sum_attach T (fun k => (F.E a.1 k:ℂ) • symbol F.s (k,a.2))

theorem substitute_mon (l : List (Label α κ)) :
    substitute F.s T (F.mon T l) = F.polynomial T l := by
  induction l with
  | nil => simp [mon,polynomial]
  | cons a l ih =>
    rw [mon,List.map_cons,List.prod_cons,map_mul,substitute_input,polynomial,List.map_cons,
      List.prod_cons]
    exact congrArg (fun p => F.line T a * p) ih

#print axioms degree_mon
#print axioms degree
#print axioms sample_input
#print axioms sample_mon
#print axioms sample_sum
#print axioms substitute_input
#print axioms substitute_mon
end Frame
end ADM.SplitWick.Wave
