import ModularTime.AreaOrbitCircle

/-! Exact equal-cost ambiguity of two rotated Gaussian references. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real
set_option maxHeartbeats 1100000
variable {A B V : Cov} {e : ℝ}

theorem ground_of_positive_pair (ha : A.ground) (hv : V.det = 1)
    (hp : 0 < A.form V) : V.ground := by
  refine ⟨?_,hv⟩
  have he := trace_identity A V
  rw [ha.2,hv] at he
  by_contra! h
  have ht := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha.1.le h) hp.le
  linarith only [he,ht,sq_pos_of_pos ha.1,sq_nonneg V.P,sq_nonneg (A.R*V.P-V.R*A.P)]

def combine (V W : Cov) (c d : ℝ) : Cov :=
  ⟨c*V.P+d*W.P,c*V.Q+d*W.Q,c*V.R+d*W.R⟩

theorem combine_form (A V W : Cov) (c d : ℝ) :
    A.form (combine V W c d) = c*A.form V+d*A.form W := by
  unfold combine form
  dsimp only
  ring

theorem combine_det (V W : Cov) (c d : ℝ) :
    (combine V W c d).det = c^2*V.det+d^2*W.det+c*d*V.form W := by
  unfold combine form det
  dsimp only
  ring

theorem common_circle (ha : A.ground) (hb : B.ground) :
    (∃ V : Cov, V.ground ∧ A.loss V = e ∧ B.loss V = e) ↔ A.price B ≤ e := by
  constructor
  · rintro ⟨V,hv,h1,h2⟩
    linarith only [lower ha hb hv.phys,h1,h2]
  intro h
  obtain ⟨W,h1,h2,hw⟩ := unit_normal ha hb
  let V := middle A B
  have hv := middle_ground ha hb
  have hm : V.form W = 0 := by
    have he : V.form W = (A.form W+B.form W)/√(4+A.loss B) := by
      unfold V middle form
      dsimp only
      ring
    rw [he,h1,h2,add_zero,zero_div]
  have h0 := price_nonneg ha hb
  have he : 0 < e+2 := by linarith
  have hp : 0 < A.price B+2 := by linarith
  let c := (e+2)/(A.price B+2)
  let d := √(c^2-1)
  have hc : 1 ≤ c := (one_le_div hp).mpr (by linarith)
  have hd : d^2 = c^2-1 := sq_sqrt (by nlinarith only [hc])
  have hs : c*(A.price B+2) = e+2 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨hx,hy⟩ := shared ha hb
  change A.form V - 2 = A.price B at hx
  change B.form V - 2 = A.price B at hy
  have hA : A.form (combine V W c d) = e+2 := by
    rw [combine_form,h1,mul_zero,add_zero,show A.form V = A.price B+2 by linarith only [hx],hs]
  have hB : B.form (combine V W c d) = e+2 := by
    rw [combine_form,h2,mul_zero,add_zero,show B.form V = A.price B+2 by linarith only [hy],hs]
  refine ⟨combine V W c d, ground_of_positive_pair ha ?_ (by rwa [hA]),?_,?_⟩
  · rw [combine_det,hm,hw,hd,show V.det = 1 from hv.2]
    ring
  · unfold loss; rw [hA];ring
  · unfold loss; rw [hB];ring

end ModularTime.Gowdy.Cov
