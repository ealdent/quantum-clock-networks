import ClockFlow.CostGround

/-! The input is a set of two positive operators. Recovering the
cost and the line commutes with changes of complex coordinates. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset
open scoped ComplexOrder
variable {N : ℕ}

theorem singular (h : 0 < N) : ¬ IsUnit (cost N) := by
  rw [isUnit_iff_isUnit_det,cost,det_diagonal,prod_eq_zero (i := (⟨0,h⟩ : Fin N))
    (mem_univ _) (by simp)]
  simp

theorem single_out (h : 0<N) (K : Op N) :
    K ∈ ({cost N,other N} : Set (Op N)) ∧ ¬ IsUnit K ↔ K = cost N := by
  have y := (other_pos h).isUnit
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨m|m,g⟩
    · exact m
    exact (g (m.symm ▸ y)).elim
  rintro rfl
  exact ⟨Or.inl rfl,singular h⟩

theorem recover_line (N : ℕ) :
    cost N + other N - (N:ℂ) • (1 : Op N) = flat N := by
  rw [resolved,add_sub_cancel_left]

variable (e : StarAlgEquiv ℂ (Op N) (Op N))

theorem axis_covariant (K P X : Op N) (w : ℝ) :
    Axis (e K) (e P) (e X) w ↔ Axis K P X w := by
  simp only [Axis,Matrix.IsHermitian,← Matrix.star_eq_conjTranspose,← map_star,
    comm,← map_mul,← map_sub,← map_smul,(EquivLike.injective e).eq_iff]

theorem op_covariant (K X : Op N) (w : ℝ) (M : Qubit) :
    localOp (e K) (e X) w M = e (localOp K X w M) := by
  simp only [localOp,diagonalPart,map_add,map_smul,map_one,map_sub,map_mul]

theorem transported {n : ℕ} (f : StarAlgEquiv ℂ (Op (2^n)) (Op (2^n)))
    (Y : Op (2^n)) (w : ℝ) :
    Axis (f (cost _)) (f (cost _) + f (other _) - ((2^n:ℕ):ℂ) • 1) Y w ↔
      ∃ k : Fin n, w=(2:ℝ)^k.val ∧ Y=f (Xbit k) := by
  have h : f (cost _) + f (other _) - ((2^n:ℕ):ℂ) • 1 = f (flat _) := by
    simpa only [map_sub,map_add,map_smul,map_one] using congrArg f (recover_line (2^n))
  obtain ⟨X,rfl⟩ := EquivLike.surjective f Y
  simp only [h,axis_covariant,binary_classification,Xbit,(EquivLike.injective f).eq_iff]

theorem joint_commutant (h : 0 < N) (A : Op N)
    (a : A * cost N = cost N * A) (b : A * other N = other N * A) :
    ∃ c : ℂ, A = c • (1 : Op N) := by
  have zero (i j : Fin N) (ne : i ≠ j) : A i j = 0 := by
    have e := comm_cost A i j
    rw [comm,← a,sub_self,zero_apply] at e
    have v : (i.val:ℂ) ≠ j.val := by exact_mod_cast (show i.val≠j.val from fun x => ne (Fin.ext x))
    exact (mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr v)
  have s : A * flat N = flat N * A := by
    rw [← recover_line, mul_sub,sub_mul,mul_add,add_mul,a,b,Matrix.mul_smul,Matrix.smul_mul,
      mul_one,one_mul]
  have same (i j : Fin N) : A i i = A j j := by
    have e := congrArg (fun M : Op N => M i j) s
    simp only [mul_apply,flat,of_apply,← sum_mul,← mul_sum] at e
    rw [sum_eq_single i (f := fun k => A i k) (fun k _ ne => zero i k (Ne.symm ne)) (by simp),
      sum_eq_single j (f := fun k => A k j) (fun k _ ne => zero k j ne) (by simp),
      mul_comm _ (A j j)] at e
    exact mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr h.ne')) e
  refine ⟨A ⟨0,h⟩ ⟨0,h⟩,Matrix.ext fun i j => ?_⟩
  by_cases z : i=j
  · subst j; simpa using same i ⟨0,h⟩
  simp [z,zero i j z]

end ClockFlow.Rungs
