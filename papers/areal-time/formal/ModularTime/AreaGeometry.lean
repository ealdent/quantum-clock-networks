import ModularTime.GowMetric

/-!
The exact price of a shared covariance. All matrices use uncentered moments
and twice the vacuum variance. The proof does not assume Gaussianity of the
competing input. A Gaussian suffices at the optimum.
-/
noncomputable section
namespace ModularTime.Gowdy
open Real
set_option maxHeartbeats 800000

structure Cov where
  P : ℝ
  Q : ℝ
  R : ℝ

namespace Cov
def det (V : Cov) := V.P*V.Q - V.R^2
def phys (V : Cov) := 0 < V.P ∧ 1 ≤ V.det
def ground (V : Cov) := 0 < V.P ∧ V.det = 1
def form (A V : Cov) := A.Q*V.P + A.P*V.Q - 2*A.R*V.R
def loss (A V : Cov) := A.form V - 2
def price (A B : Cov) := √(4 + A.loss B) - 2
def ref (r b : ℝ) : Cov := ⟨1/r, r+b^2/r, b/r⟩
variable {A B V : Cov} {r s b c x : ℝ}

theorem ground.phys (h : A.ground) : A.phys := ⟨h.1,h.2.ge⟩

theorem ref_ground (hr : 0 < r) (b : ℝ) : (ref r b).ground := by
  unfold ground ref det
  dsimp only
  exact ⟨by positivity,by field_simp; ring⟩

theorem ref_loss (hr : 0 < r) (b : ℝ) (V : Cov) :
    (ref r b).loss V = r*V.P + (V.Q-2*b*V.R+b^2*V.P)/r - 2 := by
  unfold loss form ref
  dsimp only
  field_simp
  ring

theorem ref_gap (hr : 0 < r) (hs : 0 < s) (b c : ℝ) :
    (ref r b).loss (ref s c) = ((r-s)^2+(b-c)^2)/(r*s) := by
  rw [ref_loss hr]
  unfold ref
  dsimp only
  field_simp
  ring

theorem symm (A B : Cov) : A.form B = B.form A := by unfold form; ring

theorem trace_identity (A V : Cov) :
    A.P*V.P*A.form V =
      (A.R*V.P-V.R*A.P)^2+A.det*V.P^2+V.det*A.P^2 := by
  unfold form det; ring

theorem trace_bound (ha : 0 < A.P) (hd : x^2 ≤ A.det) (hv : V.phys) :
    2*x ≤ A.form V := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hv.1)
  linarith only [trace_identity A V,sq_nonneg (A.R*V.P-V.R*A.P),
    sq_nonneg (x*V.P-A.P),mul_le_mul_of_nonneg_right hd (sq_nonneg V.P),
    mul_le_mul_of_nonneg_right hv.2 (sq_nonneg A.P)]

theorem nonneg (ha : A.ground) (hv : V.phys) : 0 ≤ A.loss V := by
  have := trace_bound ha.1 (x:=1) (by rw [ha.2];norm_num) hv
  unfold loss; linarith

theorem self (ha : A.ground) : A.form A = 2 := by
  unfold form
  have := ha.2
  unfold det at this
  linarith

theorem price_nonneg (ha : A.ground) (hb : B.ground) : 0 ≤ A.price B := by
  have hh := nonneg ha hb.phys
  unfold price
  apply sub_nonneg.mpr
  exact (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

theorem price_eq (ha : A.ground) (hb : B.ground) :
    A.loss B = A.price B*(A.price B+4) := by
  have hh := nonneg ha hb.phys
  unfold price
  linarith only [Real.sq_sqrt (by linarith : 0 ≤ 4+A.loss B)]

def middle (A B : Cov) : Cov :=
  ⟨(A.P+B.P)/√(4+A.loss B), (A.Q+B.Q)/√(4+A.loss B), (A.R+B.R)/√(4+A.loss B)⟩

theorem middle_ground (ha : A.ground) (hb : B.ground) : (middle A B).ground := by
  have hd := nonneg ha hb.phys
  have h0 : 0 < 4+A.loss B := by linarith
  have hp := ha.1
  have hq := hb.1
  refine ⟨by unfold middle; dsimp only; positivity,?_⟩
  unfold det middle
  dsimp only
  rw [div_mul_div_comm,div_pow,← pow_two,← sub_div,Real.sq_sqrt h0.le,div_eq_iff h0.ne']
  have h1 := ha.2
  have h2 := hb.2
  unfold det at h1 h2
  unfold loss form
  linarith

theorem shared (ha : A.ground) (hb : B.ground) :
    A.loss (middle A B) = A.price B ∧ B.loss (middle A B) = A.price B := by
  have hd := nonneg ha hb.phys
  have h0 : 0 < 4+A.loss B := by linarith
  have he (V : Cov) :
      V.form (middle A B) = (V.form A + V.form B)/√(4+A.loss B) := by
    unfold middle form loss
    dsimp only
    ring
  have hv : (2+A.form B)/√(4+A.loss B) = √(4+A.loss B) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr h0).ne',Real.mul_self_sqrt h0.le]
    unfold loss; ring
  change A.form (middle A B) - 2 = _ ∧ B.form (middle A B) - 2 = _
  rw [he,he,self ha,self hb,symm B A,add_comm (A.form B) 2,hv]
  exact ⟨rfl,rfl⟩

theorem lower (ha : A.ground) (hb : B.ground) (hv : V.phys) :
    2 * A.price B ≤ A.loss V + B.loss V := by
  let S : Cov := ⟨A.P+B.P,A.Q+B.Q,A.R+B.R⟩
  have hdet : S.det = 4+A.loss B := by
    have h1 := ha.2
    have h2 := hb.2
    unfold det at h1 h2
    unfold S loss det form
    dsimp only
    linarith
  have hpos : 0 ≤ 4+A.loss B := by linarith [nonneg ha hb.phys]
  have h := trace_bound (A:=S) (add_pos ha.1 hb.1)
    (x:=√(4+A.loss B)) (by rw [Real.sq_sqrt hpos,hdet]) hv
  unfold S form at h
  dsimp only at h
  unfold price loss form at *
  linarith

/-- Small pairwise mismatch transfers the domain even for large occupation. -/
theorem transfer (ha : A.ground) (hb : B.ground) (hv : V.phys) (h : A.loss B ≤ 1) :
    A.loss V ≤ 4*B.loss V + 2*A.loss B := by
  let S : Cov := ⟨4*B.P-A.P,4*B.Q-A.Q,4*B.R-A.R⟩
  have h0 := nonneg ha hb.phys
  have h1 : A.form B ≤ 3 := by unfold loss at h; linarith
  have hp : 0 < S.P := by
    have he := trace_identity A B
    rw [ha.2,hb.2] at he
    have ht := mul_le_mul_of_nonneg_left h1 (mul_pos ha.1 hb.1).le
    have hu : A.P*3*B.P-A.P^2 ≥ B.P^2 := by nlinarith only [he,ht,sq_nonneg (A.R*B.P-B.R*A.P)]
    change 0 < 4*B.P-A.P
    apply pos_of_mul_pos_right _ ha.1.le
    nlinarith only [hu,mul_pos ha.1 hb.1,sq_nonneg B.P]
  have hdet : S.det = 9-4*A.loss B := by
    have hA := ha.2
    have hB := hb.2
    unfold det at hA hB
    unfold S loss det form
    dsimp only
    linarith
  have hd : (3-A.loss B)^2 ≤ S.det := by rw [hdet]; nlinarith
  have hbound := trace_bound hp hd hv
  have eq : S.form V = 4*B.form V-A.form V := by unfold S form; dsimp only; ring
  rw [eq] at hbound
  unfold loss at hbound ⊢
  linarith

end Cov
end ModularTime.Gowdy
