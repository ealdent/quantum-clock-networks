import ModularTime.AreaTrack

/-! A small oscillator excess forces all three second moments towards the
reference covariance. The reverse estimate keeps the exact determinant. -/
noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter

namespace Track

def normSq (P Q R : ℝ) := P^2 + Q^2 + 2*R^2

theorem triple (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

theorem near {p q u b r e : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (hb : |b| ≤ 1)
    (hp : 0 < p) (hk : 1+u^2 ≤ p*q)
    (he : e = r*p+(q-2*b*u+b^2*p)/r-2) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    p*q-u^2-1 ≤ 3*e ∧ normSq (p-1/r) (q-(r+b^2/r)) (u-b/r) ≤ 408*e := by
  have hr0 : 0 < r := by linarith
  have hq : 0 ≤ q-2*b*u+b^2*p := by
    apply nonneg_of_mul_nonneg_right _ hp
    nlinarith only [hk,sq_nonneg (u-b*p)]
  have hload : r*p ≤ 3 := by linarith [div_nonneg hq hr0.le]
  have hid : r*p*e = (r*p-1)^2+(u-b*p)^2+(p*q-u^2-1) := by
    rw [he]
    field_simp
    ring
  have hu := mul_le_mul_of_nonneg_right hload he0
  have a : (r*p-1)^2 ≤ 3*e := by linarith [sq_nonneg (u-b*p)]
  have c : (u-b*p)^2 ≤ 3*e := by linarith [sq_nonneg (r*p-1)]
  have hd : p*q-u^2-1 ≤ 3*e := by linarith [sq_nonneg (u-b*p),sq_nonneg (r*p-1)]
  let dp := p-1/r
  let du := u-b/r
  have ha : dp^2 ≤ 3*e := by
    have heq : r*dp = r*p-1 := by unfold dp; field_simp
    rw [← heq,mul_pow] at a
    exact (le_mul_of_one_le_left (sq_nonneg dp) (one_le_pow₀ hr)).trans a
  have hb2 : b^2 ≤ 1 := by nlinarith [sq_abs b,pow_le_pow_left₀ (abs_nonneg _) hb 2]
  have hc : du^2 ≤ 12*e := by
    have heq : du = (u-b*p)+b*dp := by unfold du dp; ring
    have hj : (b*dp)^2 ≤ 3*e := by
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) hb2).trans ha
    rw [heq]
    nlinarith only [hj,c,sq_nonneg ((u-b*p)-b*dp)]
  have hQ : q-(r+b^2/r) = r*e + (-(r^2+b^2))*dp + (2*b)*du := by
    rw [he]; unfold dp du
    field_simp
    ring
  have h1 : (r*e)^2 ≤ 4*e := by
    rw [mul_pow]
    exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (by norm_num)
  have h2 : (-(r^2+b^2)*dp)^2 ≤ 25*(3*e) := by
    rw [mul_pow,neg_sq]
    have hu5 : r^2+b^2 ≤ 5 := by nlinarith
    have hu25 : (r^2+b^2)^2 ≤ 25 := by nlinarith [sq_nonneg b, sq_nonneg r]
    exact mul_le_mul hu25 ha (sq_nonneg _) (by norm_num)
  have h3 : (2*b*du)^2 ≤ 4*(12*e) := by
    rw [mul_pow]
    exact mul_le_mul (by nlinarith) hc (sq_nonneg _) (by norm_num)
  refine ⟨hd,?_⟩
  change dp^2+(q-(r+b^2/r))^2+2*du^2 ≤ _
  rw [hQ]
  linarith only [ha,hc,h1,h2,h3,triple (r*e) (-(r^2+b^2)*dp) (2*b*du)]

theorem reverse (p q u b : ℝ) {r : ℝ} (hr : 0 < r) :
    r*p+(q-2*b*u+b^2*p)/r-2 ≤ (p*q-u^2-1) +
      normSq (p-1/r) (q-(r+b^2/r)) (u-b/r)/2 := by
  have he : r*p+(q-2*b*u+b^2*p)/r-2 =
      (p*q-u^2-1)-(p-1/r)*(q-(r+b^2/r))+(u-b/r)^2 := by
    field_simp; ring
  rw [he,normSq]
  nlinarith only [sq_nonneg ((p-1/r)+(q-(r+b^2/r)))]

theorem plus (a b c x y z : ℝ) :
    normSq (a+x) (b+y) (c+z) ≤ 2*normSq a b c + 2*normSq x y z := by
  unfold normSq
  nlinarith only [sq_nonneg (a-x),sq_nonneg (b-y),sq_nonneg (c-z)]

end Track

namespace Moments
variable {h z : ℝ} (m : Moments h)

def adP (h z : ℝ) := 1/rate h z
def adQ (h z : ℝ) := rate h z + (adShear h z)^2/rate h z
def adR (h z : ℝ) := adShear h z / rate h z
def distAd (z : ℝ) :=
  Track.normSq (m.P z-adP h z) (m.Q z-adQ h z) (m.R z-adR h z)
def mismatch (h z : ℝ) :=
  Track.normSq (adP h z-Track.P h z) (adQ h z-Track.Q h z) (adR h z-Track.R h z)

theorem ad_near (hz : 0 < z) (hh : h ≤ z) (he : m.adExcess z ≤ 1) :
    m.impurity z ≤ 3*m.adExcess z ∧ m.distAd z ≤ 408*m.adExcess z := by
  have hp := m.hp
  have hr := rate_one h z
  have hr2 : rate h z ≤ 2 := by
    have hh0 : 0 ≤ h/z := by positivity
    have hu : h/z ≤ 1 := (div_le_one hz).mpr hh
    nlinarith [rate_sq h z,show q h z ≤ 2 by unfold q; nlinarith]
  have hb : |adShear h z| ≤ 1 := by
    rw [adShear_eq,abs_of_pos (by have := rate_pos h z; positivity)]
    rw [div_le_one (by have := rate_pos h z; positivity)]
    nlinarith only [pow_le_pow_left₀ hp.le hh 3,pow_pos hz 3,
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hr) (pow_pos hz 3).le]
  exact Track.near hr hr2 hb (m.pos z hz) (m.heis z hz) (m.adExcess_form z)
    (m.adExcess_nonneg hz) he

theorem ad_reverse (z : ℝ) : m.adExcess z ≤ m.impurity z + m.distAd z/2 := by
  rw [m.adExcess_form]
  exact Track.reverse _ _ _ _ (rate_pos h z)

theorem track_upper (z : ℝ) :
    m.track z ≤ 2*m.distAd z + 2*mismatch h z + h^8 := by
  have a := Track.plus (m.P z-adP h z) (m.Q z-adQ h z) (m.R z-adR h z)
    (adP h z-Track.P h z) (adQ h z-Track.Q h z) (adR h z-Track.R h z)
  simp only [sub_add_sub_cancel] at a
  exact add_le_add_right a _

theorem dist_upper (z : ℝ) : m.distAd z ≤ 2*m.track z + 2*mismatch h z := by
  have a := Track.plus (m.P z-Track.P h z) (m.Q z-Track.Q h z) (m.R z-Track.R h z)
    (Track.P h z-adP h z) (Track.Q h z-adQ h z) (Track.R h z-adR h z)
  simp only [sub_add_sub_cancel] at a
  have e : Track.normSq (Track.P h z-adP h z) (Track.Q h z-adQ h z)
      (Track.R h z-adR h z) = mismatch h z := by
    unfold mismatch Track.normSq; ring
  rw [e] at a
  unfold track dP dQ dR distAd Track.normSq
  unfold Track.normSq at a
  linarith only [a,pow_pos m.hp 8]

end Moments
end ModularTime.Gowdy
