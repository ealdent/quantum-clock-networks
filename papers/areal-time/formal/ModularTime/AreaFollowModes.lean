import ModularTime.AreaOrbitLowering
import ModularTime.AreaEarlyBayes

/-! A finite band of commuting pair transitions on the real form of
the Hilbert space. The field vector may include an auxiliary system.
No factorization of the state is assumed. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1250000
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Finset ι} {c n : ι → ℝ} {A B : ι → H →L[ℝ] H}

def mix (s : Finset ι) (c : ι → ℝ) (A : ι → H →L[ℝ] H) :=
  ∑ j ∈ s, c j • A j

theorem mix_apply (s : Finset ι) (c : ι → ℝ) (A : ι → H →L[ℝ] H) (x : H) :
    mix s c A x = ∑ j ∈ s, c j • A j x := by
  simp [mix,ContinuousLinearMap.sum_apply]

theorem lower_norm (hc : ∀ j ∈ s, 0 ≤ c j) (x : H)
    (ha : ∀ j ∈ s, ‖A j x‖^2 ≤ n j) :
    ‖mix s c A x‖^2 ≤ (∑ j ∈ s, c j^2)*(∑ j ∈ s, n j) := by
  rw [mix_apply]
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun j => c j • A j x)) 2
  have he : (∑ j ∈ s, ‖c j • A j x‖) = ∑ j ∈ s, c j * ‖A j x‖ := by
    refine sum_congr rfl fun j hj => ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc j hj)]
  rw [he] at ht
  exact ht.trans ((sum_mul_sq_le_sq_mul_sq s c (fun j => ‖A j x‖)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum ha) (by positivity)))

structure Transitions (s : Finset ι) (A B : ι → H →L[ℝ] H) : Prop where
  adj : ∀ i ∈ s, ∀ x y, ⟪B i x,y⟫_ℝ = ⟪x,A i y⟫_ℝ
  cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, A i (B j x) = B j (A i x)
  bound : ∀ i ∈ s, ∀ x, ‖B i x‖ ≤ ‖x‖

theorem Transitions.adjoint (h : Transitions s A B) (c : ι → ℝ) (x y : H) :
    ⟪mix s c B x,y⟫_ℝ = ⟪x,mix s c A y⟫_ℝ := by
  rw [mix_apply,mix_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun j hj => by rw [real_inner_smul_left,real_inner_smul_right,h.adj j hj]

theorem Transitions.raise (h : Transitions s A B) (c : ι → ℝ) (x : H) :
    ‖mix s c B x‖^2 ≤ ‖mix s c A x‖^2+(∑ j ∈ s, c j^2)*‖x‖^2 := by
  rw [mix_apply,mix_apply]
  refine Typical.adjoint_sum (s:=s) (fun j => c j • (A j).toLinearMap)
    (fun j => c j • (B j).toLinearMap) (fun j => c j^2) ?_ ?_ ?_ x
  · intro i hi u v
    change ⟪c i • B i u,v⟫_ℝ = ⟪u,c i • A i v⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right,h.adj i hi]
  · intro i hi j hj hne u
    change c i • A i (c j • B j u) = c j • B j (c i • A i u)
    rw [map_smul,map_smul,h.cross i hi j hj hne,smul_comm]
  intro i hi u
  change ‖c i • B i u‖^2 ≤ c i^2*‖u‖^2
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.bound i hi u) 2) (sq_nonneg _)

end ModularTime.Gowdy.Follow
