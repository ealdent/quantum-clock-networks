import SplitIIDExpand

/-! # Uniform moment bounds on every subset of the row -/
noncomputable section
namespace ADM.Split.IID
open Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι E : Type} [Ring E] [Algebra ℂ E]
variable {L : E →ₗ[ℂ] ℂ} {K : ι → E} {b : ι → ℂ} {V : ℂ} {B : ℕ → ℝ}
variable {T : Finset ι} {x : ι}
variable {D M δ : ℝ} {k : ℕ}

/-- A scalar bound for the residual binomial coefficients. -/
def coeff (B : ℕ → ℝ) (p q r : ℕ) : ℝ :=
  ∑ j ∈ range (q+1-r), (q.choose (r+j) : ℝ) * |B (p+(r+j))|

theorem coeff_nonneg (B : ℕ → ℝ) (p q r : ℕ) : 0 ≤ coeff B p q r :=
  sum_nonneg fun _ _ => by positivity

/-- Every smaller moment in the binomial tail is taken on the same complement. -/
theorem Row.tail_bound (h : Row L K b V B) (hb : ‖b x‖ ≤ 1)
    (p q r : ℕ) (hm : ∀ j ≤ q-r, ‖moment L K b T j‖ ≤ M) :
    ‖tail L K b T x p q r‖ ≤ ‖b x‖^r * (coeff B p q r * M) := by
  unfold tail coeff
  rw [Finset.sum_mul,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  simp only [term,norm_mul,norm_pow,Complex.norm_natCast]
  have hb' := pow_le_pow_of_le_one (norm_nonneg (b x)) hb (Nat.le_add_right r j)
  have hK := (h.bound x (p+(r+j))).trans (le_abs_self _)
  have hm' := hm (q-(r+j)) (by omega)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hb' (mul_le_mul hK hm'
    (norm_nonneg _) (abs_nonneg _)) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  ring

theorem weighted_bound {c : ℝ} (hc : 0 ≤ c) (hT : (∑ x ∈ T, ‖b x‖^2) ≤ D)
    (f : ι → ℂ) (hf : ∀ x ∈ T, ‖f x‖ ≤ ‖b x‖ * c) :
    ‖∑ x ∈ T, b x * f x‖ ≤ D * c := by
  calc
    _ ≤ ∑ x ∈ T, ‖b x * f x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ T, ‖b x‖^2 * c := by
      apply sum_le_sum
      intro x hx
      rw [norm_mul,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf x hx) (norm_nonneg _)
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hT hc

theorem erase_mass [DecidableEq ι] (hT : (∑ y ∈ T, ‖b y‖^2) ≤ D) (x : ι) :
    (∑ y ∈ T.erase x, ‖b y‖^2) ≤ D :=
  (sum_le_sum_of_subset_of_nonneg (erase_subset x T) fun _ _ _ => by positivity).trans hT

/-- One bound for all moments up to order k, uniform in the algebra, row,
finite subset, and coefficients of square mass at most D. -/
def Bounded (B : ℕ → ℝ) (V : ℂ) (D : ℝ) (k : ℕ) (M : ℝ) : Prop :=
  ∀ {ι E : Type} [Ring E] [Algebra ℂ E] {L : E →ₗ[ℂ] ℂ} {K : ι → E} {b : ι → ℂ},
    Row L K b V B → (∀ x, ‖b x‖ ≤ 1) → ∀ T : Finset ι,
      (∑ x ∈ T, ‖b x‖^2) ≤ D → ∀ j ≤ k, ‖moment L K b T j‖ ≤ M

theorem Row.next_bound (h : Row L K b V B) (hb : ∀ x, ‖b x‖ ≤ 1)
    (hT : (∑ x ∈ T, ‖b x‖^2) ≤ D) (hM : 0 ≤ M) (hm : Bounded B V D k M) :
    ‖moment L K b T (k+1)‖ ≤ D * (coeff B 1 k 1 * M) := by
  classical
  rw [moment_succ]
  apply weighted_bound (mul_nonneg (coeff_nonneg _ _ _ _) hM) hT
  intro x hx
  rw [h.centered_tail hx]
  have hh (j : ℕ) (hj : j ≤ k-1) : ‖moment L K b (T.erase x) j‖ ≤ M :=
    hm h hb _ (erase_mass hT x) j (by omega)
  simpa only [pow_one] using h.tail_bound (hb x) 1 k 1 hh

theorem bounded (B : ℕ → ℝ) (V : ℂ) (D : ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ Bounded B V D k M := by
  induction k with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro ι E _ _ L K b h _ T _ j hj
    rw [Nat.eq_zero_of_le_zero hj,moment,pow_zero,h.unit,norm_one]
  | succ k ih =>
    obtain ⟨M,hM,hm⟩ := ih
    refine ⟨max M (D * (coeff B 1 k 1 * M)),hM.trans_le (le_max_left _ _),?_⟩
    intro ι E _ _ L K b h hb T hT j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact (h.next_bound hb hT hM.le hm).trans (le_max_right _ _)
    exact (hm h hb _ hT j (Nat.le_of_lt_succ hj)).trans (le_max_left _ _)

#print axioms coeff_nonneg
#print axioms Row.tail_bound
#print axioms weighted_bound
#print axioms erase_mass
#print axioms Row.next_bound
#print axioms bounded
end ADM.Split.IID
