import SliceWeylModeCoordinate

/-! # Verified spacetime jets of the standing wave and the scale factor -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open TorusSpace HJ.Flow
open LatticeTT (Lattice)
open LocalHessian (sine cosine)
variable {c k : ℝ}

def scalarD (p : Lattice) (x y S C : ℝ) : One
  | none => y*S
  | some i => x*(p i:ℝ)*C

def amplitude (f : DeSitter.Mode c k) (p : Lattice) (r : ℝ) : Scalar :=
  fun t y => f.x t * eval y (sine p r)

def amplitudeD (f : DeSitter.Mode c k) (p : Lattice) (r t : ℝ) (y : Point) : One :=
  scalarD p (f.x t) (velocity f t) (eval y (sine p r)) (eval y (cosine p r))

def amplitudeDD (f : DeSitter.Mode c k) (p : Lattice) (r t : ℝ) (y : Point) : Two :=
  scalarDD p (f.x t) (velocity f t) (acceleration f t)
    (eval y (sine p r)) (eval y (cosine p r))

private theorem sine_line (p : Lattice) (r : ℝ) (y : Point) (i : I) :
    HasDerivAt (fun z : ℝ => eval (y + z • axis i) (sine p r))
      ((p i:ℝ)*eval y (cosine p r)) 0 := by
  simpa only [zero_smul,add_zero,LatticeTT.d_sine,map_smul,smul_eq_mul] using
    hasDerivAt_axis i (sine p r) y 0

private theorem cosine_line (p : Lattice) (r : ℝ) (y : Point) (i : I) :
    HasDerivAt (fun z : ℝ => eval (y + z • axis i) (cosine p r))
      (-(p i:ℝ)*eval y (sine p r)) 0 := by
  simpa only [zero_smul,add_zero,LatticeTT.d_cosine,map_smul,smul_eq_mul] using
    hasDerivAt_axis i (cosine p r) y 0

theorem wave_jet (f : DeSitter.Mode c k) (p : Lattice) (r : ℝ) :
    IsJet c (amplitude f p r) (amplitudeD f p r) (amplitudeDD f p r) := by
  have dx (t : ℝ) : HasDerivAt f.x (velocity f t / size c t) t := by
    convert f.dx t using 1
    have ha := size_pos c t
    rw [velocity]
    field_simp
  constructor
  · rintro (_|i) t y <;> dsimp only [amplitude,amplitudeD,scalarD]
    · convert (dx t).mul_const (eval y (sine p r)) using 1
      ring
    · convert (sine_line p r y i).const_mul (f.x t) using 1
      ring
  · rintro (_|i) (_|j) t y <;> dsimp only [amplitudeD,amplitudeDD,scalarD,scalarDD]
    · convert (velocity_deriv f t).mul_const (eval y (sine p r)) using 1
      ring
    · convert ((dx t).mul_const (p j:ℝ)).mul_const (eval y (cosine p r)) using 1
      ring
    · convert (sine_line p r y i).const_mul (velocity f t) using 1
      ring
    · convert (cosine_line p r y i).const_mul (f.x t * (p j:ℝ)) using 1
      ring

def logD (c t : ℝ) : One
  | none => hubble c * size c t
  | some _ => 0

def logDD (c t : ℝ) : Two
  | none, none => (hubble c * size c t)^2
  | _, _ => 0

theorem scale_jet (c : ℝ) :
    IsJet c (fun t _ => size c t ^ 2)
      (fun t _ i => size c t ^ 2 * (2 * logD c t i))
      (fun t _ i j => size c t ^ 2 *
        (2 * logDD c t i j + 4 * logD c t i * logD c t j)) := by
  constructor
  · rintro (_|i) t y <;> dsimp only [logD]
    · have ha := size_pos c t
      convert (size_deriv c t).pow 2 using 1
      norm_num
      field_simp
    · simp only [mul_zero]
      exact hasDerivAt_const 0 _
  · rintro (_|i) (_|j) t y <;> dsimp only [logDD,logD]
    · have ha := size_pos c t
      convert ((size_deriv c t).pow 2).mul (((size_deriv c t).const_mul (hubble c)).const_mul 2)
        using 1
      norm_num
      field_simp
      ring
    · simp only [mul_zero,add_zero,zero_div]
      exact hasDerivAt_const t _
    · simp only [mul_zero,zero_mul,add_zero]
      exact hasDerivAt_const 0 _
    · simp only [mul_zero,add_zero]
      exact hasDerivAt_const 0 _

#print axioms wave_jet
#print axioms scale_jet
end ADM.Slice.Tidal.Mode
