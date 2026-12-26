import ClockFlow.GroundSymmetry

/-! Pull back an invariant joint measurement along an embedding
with a fixed charge offset. Sum over stationary mixtures. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
variable {J K L : Type*} [Fintype J] [Fintype K] [DecidableEq J]
  {G : Obs J} {H P U : Obs K} {A : Matrix K J ℂ}

omit [DecidableEq J] in
theorem pullback (g : G.IsHermitian) (h : H.IsHermitian)
    (a : H*A=A*G) (p : H*P=P*H) :
    G * (Aᴴ*P*A) = Aᴴ*P*A * G := by
  have e : Aᴴ*H = G*Aᴴ := by
    simpa only [conjTranspose_mul,g.eq,h.eq] using congrArg Matrix.conjTranspose a
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← e,Matrix.mul_assoc _ H P,p,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ H A,a,← Matrix.mul_assoc]

def registerEffect (A : Matrix K J ℂ) (U P : Obs K) :=
  (U*A)ᴴ * P * (U*A)

theorem allowed_pointer (g : G.IsHermitian) (h : H.IsHermitian)
    (q : ℝ) (a : H*A=A*(G+(q:ℂ) • 1)) (u : H*U=U*H) (p : H*P=P*H) :
    G * registerEffect A U P = registerEffect A U P * G := by
  have n : (G + (q:ℂ) • 1).IsHermitian := by simp [IsHermitian,g.eq]
  have r : H * (U*A) = (U*A) * (G+(q:ℂ) • 1) := by
    rw [← Matrix.mul_assoc,u,Matrix.mul_assoc,a,← Matrix.mul_assoc]
  have v := pullback n h r p
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,add_left_inj] at v
  exact v

theorem allowed_mixture [Fintype L] (g : G.IsHermitian) (h : H.IsHermitian)
    (q : L → ℝ) (A : L → Matrix K J ℂ) (a : ∀ l, H*A l=A l*(G+(q l:ℂ) • 1))
    (u : H*U=U*H) (p : H*P=P*H) (w : L → ℝ) :
    G * (∑ l, w l • registerEffect (A l) U P) =
      (∑ l, w l • registerEffect (A l) U P) * G := by
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl
  intro l _
  rw [Matrix.mul_smul,Matrix.smul_mul,allowed_pointer g h (q l) (a l) u p]

theorem complement_law (G E : Obs J) :
    (1-G)*E = E*(1-G) ↔ G*E=E*G := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,sub_right_inj]

end ClockFlow.GroundRelation
