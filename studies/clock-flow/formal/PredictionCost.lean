import ClockFlow.OrbitPort

/-! A finite variational law with the best paired predictor as the
trial vector. A complete far port attains the minimum. -/
noncomputable section
namespace ClockFlow.Prediction
open Module Submodule Distance
variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q : ℝ} {H : Mirror E ι q}

namespace Mirror
variable (H : Mirror E ι q)

theorem orth_best (n : ℕ) (i j : ι) (k : ℕ) (h : k ≤ n) :
    inner ℝ (H.best n i) (H.reflect n (H.v j k)) =
      weight q n k * inner ℝ (H.best n i) (H.best n j) := by
  have u : H.best n i ∈ (H.tests n)ᗮ := by
    rw [best,starProjection_apply]
    exact Subtype.property _
  rw [← project _ u (H.reflect n _)]
  change inner ℝ _ (H.testMap n (H.v j k)) = _
  rw [H.eval _ _ _ h,real_inner_smul_right]

end Mirror
namespace Port
variable (P : Port H Y)

def trial (n : ℕ) (x : Y) (i : ι) := x-P.g i-q^n • P.L n (H.best n i)
def cost (n : ℕ) (x : Y) (i : ι) := ‖x-P.g i‖^2+(q^n)^2*‖H.best n i‖^2

theorem far_trial (n : ℕ) (x : Y) (i : ι) :
    P.B n (P.trial n x i) = P.B n x := by
  rw [trial,map_sub,map_sub,map_smul,P.residual,sub_neg_eq_add,sub_add_cancel]

theorem variational (n : ℕ) (x : Y) (i : ι)
    (exc : ∀ y, inner ℝ (x-P.g i) (P.L n y) = 0) :
    ‖P.B n x‖^2 ≤ P.cost n x i := by
  rw [← P.far_trial n x i]
  apply ((P.bounded n).bound _).trans
  change ‖P.trial n x i‖^2 ≤ _
  rw [trial,norm_sub_sq_real,real_inner_smul_right,exc,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_zero,mul_zero,sub_zero,cost]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (P.contract n _) 2) (sq_nonneg _))

def faithful (n : ℕ) : Prop :=
  ∀ j k, k ≤ n → ∀ z, inner ℝ (P.L n z) (P.L n (H.reflect n (H.v j k))) =
    inner ℝ z (H.reflect n (H.v j k))

def full (n : ℕ) : Prop :=
  ∀ x, (∀ j k, k ≤ n → inner ℝ x (Distance.act P.T k (P.g j+P.e j)) = 0) → P.B n x = x

theorem paired (n : ℕ) (h : P.faithful n) (i j : ι) (k : ℕ) (hk : k ≤ n) :
    inner ℝ (P.L n (H.best n i)) (Distance.act P.T k (P.e j)) =
      q^n*wave k (Sustained.pole q)*inner ℝ (H.best n i) (H.best n j) := by
  have w := h j (n-k) (Nat.sub_le _ _) (H.best n i)
  rw [P.lifted _ _ _ (Nat.sub_le _ _),Nat.sub_sub_self hk,real_inner_smul_right,
    H.orth_best _ _ _ _ (Nat.sub_le _ _),reflect_weight H.pos (Nat.sub_le _ _),
    Nat.sub_sub_self hk] at w
  linarith

theorem optimal (n : ℕ) (f : P.faithful n) (d : P.full n)
    (x : Y) (i : ι) (exc : ∀ y, inner ℝ x (P.L n y) = 0)
    (orth : ∀ j y, inner ℝ (P.g j) (P.L n y) = 0)
    (normal : ∀ j, inner ℝ (x-P.g i) (P.g j) =
      (q^n)^2*inner ℝ (H.best n i) (H.best n j)) :
    ‖P.B n x‖^2 = P.cost n x i := by
  have a : ∀ j k, k ≤ n → inner ℝ (x-P.g i) (Distance.act P.T k (P.e j)) = 0 := by
    intro j k hk
    have u : inner ℝ (x-P.g i) (P.L n (H.reflect n (H.v j (n-k)))) = 0 := by
      rw [inner_sub_left,exc,orth,sub_zero]
    rw [P.lifted _ _ _ (Nat.sub_le _ _),Nat.sub_sub_self hk,real_inner_smul_right] at u
    linarith
  have e : P.B n x = P.trial n x i := by
    rw [← P.far_trial n x i]
    apply d
    intro j k hk
    rw [add_ground (P.stationary j),trial,inner_sub_left,inner_add_right,
      real_inner_smul_right,normal,a _ _ hk,real_inner_smul_left,inner_add_right,
      real_inner_smul_right,real_inner_comm (P.g j),orth,P.paired _ f i j k hk]
    ring
  have b : inner ℝ x (P.B n x) = ‖P.B n x‖^2 := P.bounded n x
  have c := normal i
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at c
  rw [← b,e,trial,inner_sub_right,real_inner_smul_right,exc,inner_sub_right,
    real_inner_self_eq_norm_sq,cost,norm_sub_sq_real]
  linarith

end Port
end ClockFlow.Prediction
