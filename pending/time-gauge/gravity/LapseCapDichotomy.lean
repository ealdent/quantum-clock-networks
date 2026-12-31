import LapseCapExposure

/-! # Zero local volume or a failure of the spatial domain -/
noncomputable section
namespace ADM.LapseShell.Cap
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace Torus Budget Quantum
open scoped Real
set_option maxRecDepth 3400
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {out : R → R → Torus.State μ F} {κ : ℝ}

variable {d : Density Ω}

/-- ADM contact for the cap. The coefficient and density are evaluated below
from the smooth DeWitt contraction. This identity is a quantization condition. -/
def Double (u : Study R (Torus.State μ F)) (d : Density Ω) (κ : ℝ) : Prop :=
  ∀ p, u.mixed 1 p ⟨u.F p u.ψ.val,u.keeps p⟩ =
    3/4 * κ * exposure d u.ψ.val (p*p)

def contact (x : Torus.State μ F) (d : Density Ω) (κ : ℝ) : R →+ ℝ :=
  (-3/8 * κ) • exposure d x

theorem Double.contact_law (h : Double u d κ) :
    u.Kinetic (contact u.ψ.val d κ) := by
  intro p
  rw [h p]
  change _ = -2 * (-3/8 * κ * exposure d u.ψ.val (p*p))
  ring

theorem charged (hx : ¬ Collapsed d u.ψ.val) (hk : κ ≠ 0) :
    0 < |contact u.ψ.val d κ 1| := by
  have h : exposure d u.ψ.val 1 ≠ 0 := mt (exposure_zero d _).mp hx
  change 0 < |-3/8 * κ * exposure d u.ψ.val 1|
  exact abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hk) h)

theorem finite_mark (h : Position u (posTest d)) : (u.table modes).Mass 0 :=
  h.mass (by simpa only [posTest,one_pow,one_mul] using rho_int u.ψ.val)

theorem finite_back (h : Position u (posTest d)) : ∃ B, u.Bounded modes B :=
  h.base_bound (fun N _ => by
    simpa only [posTest,one_pow,one_mul] using rho_int (u.H N u.ψ))

theorem irregular (hv : ¬ Collapsed d u.ψ.val) (h : Position u (posTest d))
    (hs : u.Symmetric modes) (hk : κ ≠ 0) (hd : Double u d κ)
    (hl : u.Local modes) (hw : Implements u modes out) : Singular modes out := by
  obtain ⟨_,hR⟩ := finite_back h
  exact hw.singular (finite_mark h) (charged hv hk)
    (u.contact_of_kinetic modes hs hd.contact_law) hR hl

/-- Any jointly measurable nonnegative volume density, any representation
multiplicity and no volume moments. Only adjacent matrix elements are used.
A single fixed test family witnesses the omission in every closed extension. -/
theorem collapse_or_gap [CompleteSpace F] (h : Position u (posTest d))
    (hs : u.Symmetric modes) (hk : κ ≠ 0) (hd : Double u d κ)
    (hl : u.Local modes) (hw : Implements u modes out) :
    Collapsed d u.ψ.val ∨ Gap u modes out := by
  refine or_iff_not_imp_left.mpr fun hv => ?_
  exact domain_gap (irregular hv h hs hk hd hl hw) (finite_mark h)
#print axioms Double.contact_law
#print axioms charged
#print axioms finite_mark
#print axioms finite_back
#print axioms irregular
#print axioms collapse_or_gap

end ADM.LapseShell.Cap
