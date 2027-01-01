import ExpandingWords
import ExpandingAlgebra

/-! # The limiting normals commute, although their finite-volume parents do not -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

variable {u : Interaction} {κ b d c a m Λ : ℝ}

theorem limit_HH (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4)
    (hm : κ = m^2 + rateH c^2) (r s : R) : br (limitNormal c m r) (limitNormal c m s) = 0 := by
  have e := ((dressed_limit h hc ha hm r).bracket (dressed_limit h hc ha hm s)
    (by norm_num)).limit (by norm_num)
  simp only [dressed_HH] at e
  exact e.unique (Reaches.decay (by norm_num) _)

theorem limit_DH (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4)
    (hm : κ = m^2 + rateH c^2) (X : Vec R) (r : R) :
    br (D X) (limitNormal c m r) = Complex.I • limitNormal c m (HalfFock.transport X r) := by
  have e := ((Tracks.const _ (D X)).bracket (dressed_limit h hc ha hm r)
    (by norm_num)).limit (by norm_num)
  simp only [dressed_DH] at e
  exact e.unique (((dressed_limit h hc ha hm _).scale Complex.I).limit (by norm_num))

theorem normal_commute (hc : c ≠ 0) (m : ℝ) (r s : R) :
    br (limitNormal c m r) (limitNormal c m s) = 0 := by
  have e : Model (potential (m^2 + rateH c^2) 0 0) (m^2 + rateH c^2) 0 0 := rfl
  exact limit_HH e (show Branch (3*c^2/16) c by unfold Branch; ring)
    (show (-4/c)*c = -4 by field_simp) rfl r s

theorem shift_commute (hc : c ≠ 0) (m : ℝ) (X : Vec R) (r : R) :
    br (D X) (limitNormal c m r) = Complex.I • limitNormal c m (HalfFock.transport X r) := by
  have e : Model (potential (m^2 + rateH c^2) 0 0) (m^2 + rateH c^2) 0 0 := rfl
  exact limit_DH e (show Branch (3*c^2/16) c by unfold Branch; ring)
    (show (-4/c)*c = -4 by field_simp) rfl X r

#print axioms limit_HH
#print axioms limit_DH
#print axioms normal_commute
#print axioms shift_commute

end ADM.Quantum.Response
