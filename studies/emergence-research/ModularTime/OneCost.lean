import ModularTime.ProductHorizon

noncomputable section
namespace ModularTime.Horizon.Single
open Three Real
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K} {k : ℝ}


def R (A : Lab J H) (i : J × Bool) : H →ₗ[ℝ] H := sign i.2 • refl A i.1

theorem sym (i : J × Bool) (x y : H) : ⟪R A i x,y⟫_ℝ = ⟪x,R A i y⟫_ℝ := by
  simp only [R,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,refl_sym]

theorem iso (i : J × Bool) (x y : H) : ⟪R A i x,R A i y⟫_ℝ = ⟪x,y⟫_ℝ := by
  simp only [R,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,preserve]
  cases i.2 <;> simp [sign]

theorem pair (i : J × Bool) (x y : H) : ⟪x,R A i y⟫_ℝ = ⟪y,R A i x⟫_ℝ := by
  rw [← sym,real_inner_comm]

def move (A : Lab J H) (k : ℝ) (i : J × Bool) (p : H × H) : H × H :=
  ((1/2:ℝ) • (p.2 + R A i p.1), (1/2:ℝ) • (R A i p.2 - k⁻¹ • p.1))

def packet (A : Lab J H) (k : ℝ) : List (J × Bool) → H × H
  | [] => (A.g,A.g)
  | i::t => move A k i (packet A k t)

def cost (k : ℝ) (p : H × H) := ⟪p.1,p.1⟫_ℝ + k * ⟪p.2,p.2⟫_ℝ

theorem move_cost (i : J × Bool) (p : H × H) (hk : 0 < k) :
    cost k (move A k i p) = (1+k⁻¹)/4 * cost k p := by
  simp only [move,cost,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,iso, sym i p.1 p.2,sym i p.2 p.1,pair i p.1 p.2]
  field_simp
  ring

theorem packet_cost (t : List (J × Bool)) (hg : ‖A.g‖ = 1) (hk : 0 < k) :
    cost k (packet A k t) = ((1+k⁻¹)/4)^t.length * (1+k) := by
  induction t with
  | nil => simp [packet,cost,real_inner_self_eq_norm_sq,hg]
  | cons i t ih => rw [packet,move_cost i _ hk,ih,List.length_cons,pow_succ]; ring

def weight (A : Lab J H) (k : ℝ) (i : J × Bool) (p : H × H) :=
  ⟪p.1,R A i (p.1 + k • p.2)⟫_ℝ + k*⟪p.2,R A i (p.1 - p.2)⟫_ℝ

theorem shifted (x y : H) (s : ℝ) :
    2*s*⟪x,y⟫_ℝ ≤ s^2 * ⟪x,x⟫_ℝ + ⟪y,y⟫_ℝ := by
  have h := real_inner_self_nonneg (x := s • x - y)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x y] at h
  linarith

theorem shift_packet (i : J × Bool) (p : H × H) (hk : 0 < k) (s : ℝ)
    (hs : s^2 = 1+k) :
    s*weight A k i p ≤ (1+k)*cost k p := by
  have f := shifted p.1 (R A i (p.1 + k • p.2)) s
  have g := mul_le_mul_of_nonneg_left (shifted p.2 (R A i (p.1 - p.2)) s) hk.le
  rw [iso,hs] at f g
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right] at f g
  unfold weight cost
  linarith

theorem bound (i : J × Bool) (t : List (J × Bool)) (hg : ‖A.g‖ = 1) (hk : 0 < k) :
    |weight A k i (packet A k t)/(1+k)| ≤ √(1+k) * ((1+k⁻¹)/4)^t.length := by
  have hs : 0 < √(1+k) := by positivity
  have ha := shift_packet (A := A) i (packet A k t) hk _ (Real.sq_sqrt (by positivity))
  have hb := shift_packet (A := A) i (packet A k t) hk (-√(1+k))
    (by rw [neg_sq,Real.sq_sqrt (by positivity)])
  rw [packet_cost t hg hk] at ha hb
  rw [abs_div,abs_of_pos (show 0 < 1+k by positivity),div_le_iff₀ (by positivity),
    ← mul_le_mul_iff_right₀ hs,← abs_of_pos hs,← abs_mul,abs_of_pos hs,
    ← mul_assoc,← mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ModularTime.Horizon.Single

