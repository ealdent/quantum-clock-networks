import ClockFlow.PredictionCost

/-! Finite symmetric relations, before reflecting. Their spans are
nested even for experiments at completely unrelated distances. -/
noncomputable section
namespace ClockFlow.Prediction

structure Family (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℝ)
    extends Mirror E ι q where
  extra : ℕ → Set E
  growExtra : Monotone extra
  rev : ∀ m n, m+1 = 2*n → ∀ z ∈ extra m, R n z ∈ extra m

namespace Family
open Mirror Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Family E ι q)

def row (i : ι) (j : ℕ) :=
  (1+q^2) • H.v i (j+1) - q • (H.v i j+H.v i (j+2))
def rows (m : ℕ) := span ℝ ({u | ∃ i j, j < m ∧ H.row i j = u} ∪ H.extra m)
def fit (m : ℕ) (i : ι) := (H.rows m)ᗮ.starProjection (H.v i 0)
def energy (m : ℕ) (i : ι) := ‖H.fit m i‖^2
def drop (m : ℕ) (i : ι) := ‖H.fit m i-H.fit (m+1) i‖

theorem fit_mem (m : ℕ) (i : ι) : H.fit m i ∈ (H.rows m)ᗮ := by
  rw [fit,starProjection_apply]
  exact Subtype.property _

theorem fit_first (m : ℕ) (i : ι) :
    inner ℝ (H.fit m i) (H.v i 0) = H.energy m i := by
  rw [energy,← real_inner_self_eq_norm_sq,← project _ (H.fit_mem m i)]
  rfl

omit [CompleteSpace E] in
theorem grow {m n : ℕ} (h : m ≤ n) : H.rows m ≤ H.rows n := by
  apply span_mono
  rintro _ (⟨i,j,r,rfl⟩|u)
  · exact Or.inl ⟨i,j,lt_of_lt_of_le r h,rfl⟩
  exact Or.inr (H.growExtra h u)

theorem fit_inner {m n : ℕ} (h : m ≤ n) (i : ι) :
    inner ℝ (H.fit n i) (H.fit m i) = H.energy n i := by
  have u := orthogonal_le (H.grow h) (H.fit_mem n i)
  rw [show H.fit m i = (H.rows m)ᗮ.starProjection (H.v i 0) from rfl,project _ u,H.fit_first]

theorem fit_loss {m n : ℕ} (h : m ≤ n) (i : ι) :
    ‖H.fit m i-H.fit n i‖^2 = H.energy m i-H.energy n i := by
  rw [norm_sub_sq_real,real_inner_comm,H.fit_inner h]
  unfold energy
  ring

theorem fit_le (m : ℕ) (i : ι) : ‖H.fit m i‖ ≤ ‖H.v i 0‖ :=
  norm_starProjection_apply_le _ _

theorem drop_eq (m : ℕ) (i : ι) : H.drop m i ^2 = H.energy m i-H.energy (m+1) i :=
  H.fit_loss (Nat.le_succ m) i

theorem equation (m : ℕ) (i j : ι) (k : ℕ) (a : k < m) :
    (1+q^2)*inner ℝ (H.fit m i) (H.v j (k+1)) =
    q*(inner ℝ (H.fit m i) (H.v j k)+inner ℝ (H.fit m i) (H.v j (k+2))) := by
  have e := ((H.rows m).mem_orthogonal' _).mp (H.fit_mem m i) (H.row j k)
    (subset_span (Or.inl ⟨j,k,a,rfl⟩))
  rwa [row,inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_add_right,sub_eq_zero] at e

end Family
end ClockFlow.Prediction
