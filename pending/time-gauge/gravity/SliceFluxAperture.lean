import SliceFluxComparison

/-! # Combine two shifted quadratures to cancel the local phase -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (Space)
variable {U : R} {x : Space}

def aperture (T : R) (m : Label) (b : Bool) (f : R) : Data :=
  times (plane m.val.1 m.val.2) (f * S T (freq m.val.1) m.val.1 (offset b))

theorem aperture_read (h : Spacelike T) (X : Vec R) (m : Label) (b : Bool) (f : R) :
    avg (dot (drag X (aperture T m b f)) (wave T (m,b))) =
      4 * avg (slip T 0 X m.val.1 * f * (S T (freq m.val.1) m.val.1 (offset b))^2) := by
  have he := motion_pair h 0 X (aperture T m b f) m (offset b)
  have hz : curlOp 0 = 0 := by simpa only [sub_self] using curl_sub 0 0
  rw [tangentDensity,_root_.zero_smul,hz,add_zero] at he
  change avg (dot _ (datum T m (offset b))) = _
  rw [he,aperture,dot_plane,mul_smul_comm,map_smul,smul_eq_mul]
  simp only [sq,mul_assoc]

theorem two_phases (T : R) (m : Label) :
    S T (freq m.val.1) m.val.1 (offset false) ^ 2 +
      S T (freq m.val.1) m.val.1 (offset true) ^ 2 = 1 := by
  apply eval_ext
  intro x
  simp only [map_add,map_pow,map_one,S_eval,offset,arg,add_zero,← sub_eq_add_neg,
    Real.sin_sub_pi_div_two,neg_sq,Real.sin_sq_add_cos_sq]

def pairPort (k : Spacelike U) (x : Space) (T W W' : R) (j : I) (m : Label) (f : R) :=
  comparePort k x (m,false) T W W' j (aperture T m false f) +
  comparePort k x (m,true) T W W' j (aperture T m true f)

theorem pairPort_eq (h : Spacelike T) (k : Spacelike U) (hx : ‖x‖ = 1)
    (W W' : R) (j : I) (m : Label) (f : R) :
    pairPort k x T W W' j m f =
      4 * avg (slip T 0 (fun l => up T W l j) m.val.1 * f) := by
  rw [pairPort,comparePort_eq h k hx,comparePort_eq h k hx,aperture_read h,
    aperture_read h,← mul_add,← map_add,← mul_add,two_phases,mul_one]
#print axioms aperture_read
#print axioms two_phases
#print axioms pairPort_eq

end ADM.Slice.GraphFlux.ProperNormal
