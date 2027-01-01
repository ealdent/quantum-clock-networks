import SliceFluxAperture

/-! # Identify the induced inverse metric using only signed port slopes -/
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

def positiveAxis (i : I) : Label := ⟨(basisVector i,0),axis_ne i⟩
def negativeAxis (i : I) : Label := ⟨(-basisVector i,0),neg_ne_zero.mpr (axis_ne i)⟩

/-- Four reference quadratures. The observed values are derivatives of
    binary probabilities in the strength and the two displacements. -/
def infer (k : Spacelike U) (x : Space) (T W W' : R) (i j : I) (f : R) :=
  (pairPort k x T W W' j (positiveAxis i) f -
    pairPort k x T W W' j (negativeAxis i) f) / 8

theorem infer_eq (h : Spacelike T) (k : Spacelike U) (hx : ‖x‖ = 1)
    (W W' : R) (i j : I) (f : R) :
    infer k x T W W' i j f = avg (up T W i j * f) := by
  rw [infer,pairPort_eq h k hx,pairPort_eq h k hx,← mul_sub,← map_sub,← sub_mul]
  let X : Vec R := fun l => up T W l j
  have he : slip T 0 X (positiveAxis i).val.1 - slip T 0 X (negativeAxis i).val.1 =
      X i + X i := by
    change slip T 0 X (basisVector i) - slip T 0 X (-basisVector i) = _
    rw [slip_axis,slip_revAxis]
    abel
  rw [he,add_mul,map_add]
  unfold X
  ring

theorem unique_from_ports (h : Spacelike T) (k : Spacelike U) (hx : ‖x‖ = 1)
    (W W' : R) (Q : Tensor R) :
    (∀ i j f, infer k x T W W' i j f = avg (Q i j * f)) ↔ Q = up T W := by
  constructor
  · intro he
    funext i j
    apply sub_eq_zero.mp
    apply scalar_separate
    intro f
    rw [sub_mul,map_sub,← he,infer_eq h k hx,sub_self]
  · rintro rfl i j f
    exact infer_eq h k hx W W' i j f

theorem measured_inverse (c : ℝ) {τ : R} (h : Spacelike (conformal c τ))
    (k : Spacelike U) (hx : ‖x‖ = 1) (Q : Tensor R)
    (he : ∀ i j f, infer k x (conformal c τ) (reciprocalScale c (conformal c τ))
      (reciprocalSlope c) i j f = avg (Q i j * f)) (i j : I) :
    ∑ l, Q i l * down (conformal c τ) (scaleFactor c τ) l j = if i=j then 1 else 0 := by
  rw [(unique_from_ports h k hx _ _ Q).mp he]
  exact physical_inverse c h i j
#print axioms infer_eq
#print axioms unique_from_ports
#print axioms measured_inverse

end ADM.Slice.GraphFlux.ProperNormal
