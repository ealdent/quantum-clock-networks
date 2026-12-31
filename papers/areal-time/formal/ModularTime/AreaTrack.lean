import ModularTime.GowAdiabatic

/-! An approximate covariance with a residual of order h^5 in the exact
moment equation. It is a comparison polynomial, not an assumed quantum state. -/
noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 850000

namespace Track
variable {h z : ℝ}

def P (h z : ℝ) := 1 - (h/z)^2/8 + 27*(h/z)^4/128
def Q (h z : ℝ) := 1 + (h/z)^2/8 - 25*(h/z)^4/128
def R (h z : ℝ) := (h/z)^3/8 - 27*(h/z)^5/64

theorem dp (hh : 0 < h) (hz : 0 < z) :
    HasDerivAt (P h) (2*R h z/h) z := by
  unfold P R
  convert (((hasDerivAt_const z (1:ℝ)).sub (((ratio h hz).fun_pow 2).div_const 8)).add
    ((((ratio h hz).fun_pow 4).const_mul 27).div_const 128)) using 1
  norm_num
  field_simp
  ring

theorem dq (hh : 0 < h) (hz : 0 < z) :
    HasDerivAt (Q h) (-2*q h z*R h z/h - 27*h^6/(128*z^7)) z := by
  unfold Q R q
  convert (((hasDerivAt_const z (1:ℝ)).add (((ratio h hz).fun_pow 2).div_const 8)).sub
    ((((ratio h hz).fun_pow 4).const_mul 25).div_const 128)) using 1
  norm_num
  field_simp
  ring

theorem dr (hh : 0 < h) (hz : 0 < z) :
    HasDerivAt (R h) ((Q h z-q h z*P h z)/h + 1107*h^5/(512*z^6)) z := by
  unfold P Q R q
  convert ((((ratio h hz).fun_pow 3).div_const 8).sub
    ((((ratio h hz).fun_pow 5).const_mul 27).div_const 64)) using 1
  norm_num
  field_simp
  ring

end Track
namespace Moments
variable {h z s t : ℝ} (m : Moments h)

def impurity (z : ℝ) := m.P z*m.Q z - (m.R z)^2 - 1

theorem impurity_nonneg (hz : 0 < z) : 0 ≤ m.impurity z := by
  unfold impurity
  linarith [m.heis z hz]

theorem impurity_deriv (hz : 0 < z) : HasDerivAt m.impurity 0 z := by
  have hh := m.hp
  unfold impurity
  convert ((((m.dp z hz).mul (m.dq z hz)).sub ((m.dr z hz).fun_pow 2)).sub_const 1) using 1
  norm_num
  field_simp
  ring

theorem impurity_conserved (hs : 0 < s) (ht : 0 < t) : m.impurity t = m.impurity s := by
  have hmin := lt_min hs ht
  have he := (convex_Icc (min s t) (max s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u v => (m.impurity_deriv (hmin.trans_le v.1)).hasDerivWithinAt)
    (C:=0) (fun _ _ => by simp) (left_end s t) (right_end s t)
  simpa [sub_eq_zero] using he

def dP (z : ℝ) := m.P z - Track.P h z
def dQ (z : ℝ) := m.Q z - Track.Q h z
def dR (z : ℝ) := m.R z - Track.R h z

def track (z : ℝ) := (m.dP z)^2 + (m.dQ z)^2 + 2*(m.dR z)^2 + h^8

theorem track_pos (z : ℝ) : 0 < m.track z := by
  have := m.hp
  unfold track; positivity

def drift (z : ℝ) :=
    -(h/z^2)*(m.dP z+m.dQ z)*m.dR z +
      (27*h^6/(64*z^7))*m.dQ z - (1107*h^5/(128*z^6))*m.dR z

theorem track_deriv (hz : 0 < z) : HasDerivAt m.track (m.drift z) z := by
  have hh := m.hp
  have p : HasDerivAt m.dP (2*m.dR z/h) z := by
    unfold dP dR
    convert (m.dp z hz).sub (Track.dp hh hz) using 1
    ring
  have a : HasDerivAt m.dQ (-2*q h z*m.dR z/h + 27*h^6/(128*z^7)) z := by
    unfold dQ dR
    convert (m.dq z hz).sub (Track.dq hh hz) using 1
    ring
  have r : HasDerivAt m.dR ((m.dQ z-q h z*m.dP z)/h - 1107*h^5/(512*z^6)) z := by
    unfold dP dQ dR
    convert (m.dr z hz).sub (Track.dr hh hz) using 1
    ring
  unfold track
  convert ((((p.fun_pow 2).add (a.fun_pow 2)).add ((r.fun_pow 2).const_mul 2)).add_const
    (h^8)) using 1
  unfold drift q
  norm_num
  field_simp
  ring

end Moments
end ModularTime.Gowdy
