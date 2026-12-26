import ClockFlow.FluxRecord

/-! Reading the joint energy labels forces symmetric diagonal
masses. A two-coordinate test bounds the remaining skew. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I] {W : Double I} {A : Edge I}

def label (i : I) := beam 1 (Pi.single i (1:ℂ))
omit [Fintype I] in
theorem label_entry (i j k : I) :
    label i j k = if j=i ∧ k=i then 1 else 0 := by
  simp [label,beam_entry,Pi.single_apply,ite_and]
  split_ifs <;> simp

theorem label_ray (i : I) : Ray (label i) := by
  refine ⟨1,Pi.single i 1,by norm_num,?_,rfl⟩
  simp [bracket,Pi.single_apply,apply_ite conj]

theorem label_pair {i j : I} (n : i ≠ j) : Pair (label i) (label j) := by
  refine ⟨label_ray i,label_ray j,orthogonal 1 1 ?_⟩
  simp [bracket,Pi.single_apply,apply_ite conj,mul_ite,Ne.symm n]

theorem read_label (W : Double I) (i j : I) :
    joint W (label i) (label j) = (W (i,j) (i,j)).re := by
  rw [joint_sum,sum_eq_single (i,j)]
  · rw [sum_eq_single (i,j)]
    · simp [label_entry]
    · rintro ⟨u,v⟩ _ n
      simp [Prod.mk.injEq] at n
      by_cases h : u=i
      · simp [label_entry,n h]
      simp [label_entry,h]
    simp
  · rintro ⟨u,v⟩ _ n
    simp [Prod.mk.injEq] at n
    by_cases h : u=i
    · simp [label_entry,n h]
    simp [label_entry,h]
  simp

theorem symmetry (h : W.IsHermitian) (f : Fits W A) : Balanced W := by
  rintro ⟨i,j⟩
  by_cases n : i=j
  · subst j; rfl
  have e := f _ _ (label_pair n)
  rw [imbalance,read_label,read_label] at e
  have z : flux A (label i) (label j) = 0 := by
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    simp [angle,label_entry,apply_ite Complex.im]
  rw [z,sub_eq_zero] at e
  have r (x : I × I) : (W x x).im = 0 := by
    have t := congrArg Complex.im (h.apply x x)
    rw [← starRingEnd_apply,Complex.conj_im] at t
    linarith
  exact Complex.ext e ((r _).trans (r _).symm)

omit [DecidableEq I] in
theorem cross_bound (h : W.PosSemidef) (x y : I × I) :
    |2*(W x y).im| ≤ (W x x).re + (W y y).re := by
  obtain ⟨G,f⟩ := gram_factor h
  rw [f,f,f,Complex.re_sum,Complex.re_sum,Complex.im_sum,mul_sum,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  simp only [Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg ((G k x).re-(G k y).im),sq_nonneg ((G k x).im+(G k y).re)]
  nlinarith [sq_nonneg ((G k x).re+(G k y).im),sq_nonneg ((G k x).im-(G k y).re)]

end ClockFlow.Flux.Record
