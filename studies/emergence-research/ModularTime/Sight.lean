import ModularTime.StateExtension

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

def unit (a : I → ℝ) := ∑ i, a i ^ 2 = 1

def has_reading (x q : I → ℝ) (b : ℝ) := ∃ c d : I → ℝ,
  unit c ∧ unit d ∧ (∀ i, c i ≠ 0 ∧ d i ^ 2 = q i) ∧
  moments x (fun i => d i*c i) b

variable {x q c d : I → ℝ} {b : ℝ}

theorem realizes (p : Function.Injective x) (l : ∀ i, 0 < x i) (k : b ≠ 0)
    (g : ∀ i, 0 < q i) (n : ∑ i, q i = 1) (w : b^2 * cost x q = 1) :
    has_reading x q b := by
  let d := fun i => Real.sqrt (q i)
  let c := fun i => b * card x i / d i
  have a (i) : d i ≠ 0 := (Real.sqrt_pos.2 (g _)).ne'
  have t (i) : d i ^ 2 = q i := Real.sq_sqrt (g _).le
  refine ⟨c,d,?_,?_,fun i => ⟨div_ne_zero (mul_ne_zero k (card_nonzero p l _)) (a _),t i⟩,?_⟩
  · unfold unit
    simp only [c,div_pow,mul_pow,t,mul_div_assoc,← mul_sum]
    exact w
  · simpa only [unit,t] using n
  apply (interpolated p).mpr
  intro i
  exact mul_div_cancel₀ _ (a i)

omit [DecidableEq I] in
theorem complexify (m : moments x (fun i => d i*c i) b) :
    matching x (fun i => c i) (fun i => d i) b := by
  intro k l
  have r := congrArg (fun s : ℝ => (s:ℂ)) (m k l)
  simpa using r

theorem only (p : Function.Injective x) (l : ∀ i, 0 < x i) (k : b ≠ 0)
    (u : has_reading x q b) : b^2 * cost x q = 1 := by
  obtain ⟨c,d,a,_,z,m⟩ := u
  have v (y : I → ℝ) : population (fun i => y i) = fun i => y i^2 := by
    funext i
    simp [population,Complex.norm_real]
  have h := ratio p l k (complexify m) (by rw [v];exact a)
  rw [v,show (fun i => d i^2) = q from funext fun i => (z i).2] at h
  exact h

omit [DecidableEq I] in
theorem constant [Nonempty I] (m : moments x (fun i => d i*c i) b) :
    ∑ i, d i*c i = b := by simpa using m 0 Fintype.card_pos

omit [DecidableEq I] in
theorem probabilities [Nonempty I] (m : moments x (fun i => d i*c i) b)
    (n : unit d) {P R : ℝ} (a : P^2+R^2 = 1) :
    dot (state d P R) (state d P R) = 1 ∧
    dot (state d P R) (c,0) = P*b ∧ dot (state d P 0) (state d P 0) = P^2 := by
  have k : ∑ i, P*d i*(P*d i) = P^2 := by
    simp only [← sq,mul_pow,← mul_sum,show ∑ i, d i ^ 2 = 1 from n,mul_one]
  simp only [dot,state,k,mul_zero,add_zero]
  rw [← sq R]
  refine ⟨a,?_,trivial⟩
  simp_rw [mul_assoc,← mul_sum,constant m]

end ModularTime.Krylov
end
