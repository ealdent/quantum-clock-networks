import ClockFlow.CutLaw

/-! Scalar profile on an eigenspace of the first reading. The last
reading need not be scalar. At equality every separating cut has the
same prescribed action on the ground state after projection. -/
noncomputable section
namespace ClockFlow.Distance
open Module
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] {t z : ℝ} {k l m : ℕ}

def divisor (c z : ℝ) := 1+(c^2-1)*z
def frontier (c z : ℝ) := (1-z)/divisor c z
def both (c b r z : ℝ) := b*c*z + r*(1-z)
def cumulative (c b r z : ℝ) := (b*c*z) / both c b r z

theorem divisor_pos {c : ℝ} (q : 1 ≤ c) (p : 0 ≤ z) : 0 < divisor c z :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by nlinarith) p)

theorem both_pos {c b r : ℝ} (hc : 1 ≤ c) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (p : z ∈ Set.Icc (0:ℝ) 1) : 0 < both c b r z := by
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr p.2)
  have f := mul_nonneg (show 0 ≤ b*c-1 by nlinarith) p.1
  unfold both
  linarith

namespace Spectrum
variable (S : Spectrum J E t) (B : End ℝ E) (v a : E)

theorem one_input (p : S.P a = z • v) (m : ℕ) :
    S.input m v a = divisor (wave m t) z • v := by
  rw [input,divisor,p]
  module

theorem one_aim (p : S.P a = z • v) (k l m : ℕ) :
    S.aim v a k l m = both (wave m t) (wave k t) (wave l t) z • v := by
  rw [aim,both,p]
  module

theorem one_deficit (ht : 1 < t) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (p : S.P a = z • v) (n : ‖v‖ = 1) (m : ℕ) :
    S.deficit m B v a = divisor (wave m t) z ^ 2 * (frontier (wave m t) z - ‖B v‖^2) := by
  have e := divisor_pos (exterior_ge ht m) hz.1
  rw [deficit,S.one_input _ _ p,p,real_inner_smul_left,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,n,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,frontier]
  field_simp

theorem profile (ht : 1 < t) (hz : z ∈ Set.Icc (0:ℝ) 1) (h : S.P v = v)
    (p : inner ℝ v a = ‖a‖^2) (eig : S.P a = z • v) (nv : ‖v‖ = 1)
    (r : detector B) (far : ∀ n ≤ m, B ((S.T^n) a) = 0) (e : k+l = m)
    (U : End ℝ E) (u : detector U)
    (left : ∀ n ≤ k, U ((S.T^n) a) = (S.T^n) a)
    (right : ∀ n ≤ l, U ((S.T^n) (B v)) = 0) :
    let c := wave m t
    let b := wave k t
    let f := wave l t
    ‖cumulative c b f z • v - S.P (U v)‖^2 ≤
      (f*divisor c z/both c b f z)^2 * (frontier c z - ‖B v‖^2) := by
  dsimp only
  have g := S.cut_probability B v a ht h p r far e U u left (fun i hi => by
    rw [S.one_input _ _ eig,map_smul,map_smul,map_smul,right i hi,smul_zero])
  rw [eig,S.one_aim _ _ eig,map_smul,map_smul,S.one_deficit _ _ _ ht hz eig nv] at g
  have pos := both_pos (exterior_ge ht m) (exterior_ge ht k) (exterior_ge ht l) hz
  let F := both (wave m t) (wave k t) (wave l t) z
  have eq : (wave k t * wave m t) • z • v - F • S.P (U v) =
      F • (cumulative (wave m t) (wave k t) (wave l t) z • v - S.P (U v)) := by
    rw [smul_sub,cumulative,smul_smul,smul_smul]
    unfold F
    rw [mul_div_cancel₀ _ pos.ne']
  rw [eq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at g
  unfold F at g
  rw [div_pow,mul_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos pos)]
  linarith

end Spectrum
end ClockFlow.Distance
