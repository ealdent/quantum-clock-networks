import ClockFlow.FluxProcess
import ClockFlow.FluxRay

/-! A skew perturbation of replacement by the stationary state. -/
noncomputable section
namespace ClockFlow.Flux
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℝ} {A : Edge I}

def matching (A : Edge I) : Edge (I × I) := fun x y =>
  if x.1 = x.2 ∧ y.1 = y.2 then -A x.2 y.2 else 0

def mixer (p : I → ℝ) (A : Edge I) : Double I :=
  phaseBlock (fun x => p x.2) (matching A)

omit [Fintype I] in
theorem matching_skew (h : Skew A) : Skew (matching A) := by
  intro x y
  simp [matching,h x.2 y.2,and_comm]
  split_ifs <;> simp

theorem mixer_positive (h : Skew A) (b : Budget p A) : (mixer p A).PosSemidef := by
  apply block_positive (matching_skew h)
  rintro ⟨a,i⟩
  rw [Fintype.sum_prod_type]
  by_cases k : a=i
  · simpa [matching,k,apply_ite abs] using b i
  simpa [matching,k] using b.nonneg i

theorem mixed_entry (p : I → ℝ) (A : Edge I) (M : Obs I) (i j : I) :
    act (mixer p A) M i j =
    (if i=j then trace M * p i else 0) - Complex.I * A i j * M i j := by
  change (∑ a, ∑ b, mixer p A (a,i) (b,j) * M a b) = _
  by_cases k : i=j
  · subst j
    simp [mixer,phaseBlock,diagonal_apply,matching,add_mul,sum_add_distrib,
      ite_and,apply_ite Complex.ofReal,ite_mul,mul_ite,trace,← mul_sum]
    ring
  simp [mixer,phaseBlock,matching,k,ite_and,apply_ite Complex.ofReal,ite_mul,mul_ite]

theorem mixer_tp (h : Skew A) (unit : ∑ i, p i = 1) (M : Obs I) :
    trace (act (mixer p A) M) = trace M := by
  rw [trace]
  simp only [diag_apply,mixed_entry,if_true,skew_diag h,Complex.ofReal_zero,mul_zero,
    zero_mul,sub_zero,← mul_sum,← Complex.ofReal_sum,unit,Complex.ofReal_one,mul_one]

theorem mixer_fixed (h : Skew A) (unit : ∑ i, p i = 1) :
    act (mixer p A) (diagonal (fun i => (p i : ℂ))) = diagonal (fun i => (p i : ℂ)) := by
  ext i j : 1
  rw [mixed_entry,trace_diagonal,← Complex.ofReal_sum,unit]
  by_cases k : i=j
  · subst j
    simp [skew_diag h]
  simp [k]

theorem mixer_physical (h : Skew A) (b : Budget p A) (unit : ∑ i, p i = 1) :
    Physical (act (mixer p A)) := physical (mixer_positive h b) (mixer_tp h unit)

theorem mixer_probability (p : I → ℝ) (A : Edge I) {M : Obs I} (m : Ray M) (N : Obs I) :
    observe (act (mixer p A)) M N = weight p N + flux A M N := by
  change (trace (act (mixer p A) M * N)).re = _
  rw [trace]
  simp only [diag_apply,Matrix.mul_apply,mixed_entry,m.trace_one,one_mul,sub_mul,
    sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,Complex.sub_re,Complex.re_sum]
  rw [sub_eq_add_neg]
  congr 1
  · simp [weight]
  unfold flux
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  simp [Complex.mul_re,Complex.mul_im,angle]
  ring

theorem mixer_net (p : I → ℝ) (h : Skew A) {M N : Obs I} (m : Ray M) (n : Ray N) :
    net (weight p) (observe (act (mixer p A))) M N =
      (weight p M + weight p N)*flux A M N := by
  unfold net
  rw [mixer_probability p A m,mixer_probability p A n,skew_flux h M N]
  ring

end ClockFlow.Flux
