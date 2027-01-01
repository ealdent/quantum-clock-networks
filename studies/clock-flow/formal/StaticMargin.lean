import ClockFlow.StaticBounds

/-! A normalized signed score compares any finite menu with a candidate. A score incompatible with every allowed state rules out a fit. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module
variable {T E D : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace D] [AddCommGroup D] [Module ℝ D] [T2Space D] [FiniteDimensional ℝ D]
  {W : Set E} {F : T → E →L[ℝ] ℝ} {p δ : T → ℝ} {A : Set T} {s : Finset T}
variable [Fintype T]

def margin (p δ c y : T → ℝ) := ∑ t, (c t*(p t-y t)-|c t| * δ t)

def witness (W : Set E) (F : T → E →L[ℝ] ℝ) (p δ : T → ℝ) :=
  ∃ c : T → ℝ, ∑ t, |c t|=1 ∧ ∀ x ∈ W, 0<margin p δ c (fun t => F t x)

theorem sound (v : witness W F p δ) : ¬fits W F p δ Set.univ := by
  obtain ⟨c,_,h⟩ := v
  rintro ⟨x,b,y⟩
  refine not_lt_of_ge (sum_nonpos ?_) (h x b)
  intro t _
  apply sub_nonpos.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (y t (Set.mem_univ t)) (abs_nonneg _)

theorem coordinates (f : StrongDual ℝ (T → ℝ)) :
    ∃ c : T → ℝ, ∀ y : T → ℝ, f y=∑ t, c t*y t := by
  classical
  refine ⟨fun t => f (Pi.single t 1),?_⟩
  intro y
  have e : (∑ t, y t • (Pi.single t 1 : T → ℝ))=y := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e]
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem normalize (c : T → ℝ) (w : W.Nonempty)
    (h : ∀ x ∈ W, 0<margin p δ c (fun t => F t x)) : witness W F p δ := by
  let z := ∑ t, |c t|
  have k : 0<z := by
    by_contra! n
    have b : z=0 := le_antisymm n (sum_nonneg fun _ _ => abs_nonneg _)
    have i : ∀ t, c t=0 := fun t =>
      abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun t _ => abs_nonneg (c t))).mp b t (mem_univ _))
    obtain ⟨x,a⟩ := w
    simpa [margin,i] using h x a
  refine ⟨fun t => c t/z,?_,?_⟩
  · simp_rw [abs_div,abs_of_pos k]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,← div_eq_mul_inv]
    exact div_self k.ne'
  intro x a
  have j := div_pos (h x a) k
  unfold margin at *
  rw [div_eq_mul_inv,Finset.sum_mul] at j
  have e : ∀ i, c i/z*(p i-F i x)-|c i/z| * δ i=(c i*(p i-F i x)-|c i| * δ i)/z := by
    intro i
    rw [abs_div,abs_of_pos k]
    ring
  simp_rw [e,div_eq_mul_inv]
  exact j

end ClockFlow.StaticTest
