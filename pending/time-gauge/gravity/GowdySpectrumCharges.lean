import GowdySpectrumCalibration

/-!
# Area-independent rotation tests

A probe can specify two ordinary spatial harmonic rotations without
knowing a squeezed basis or the integration endpoints. We characterize
the simultaneous spectral values directly on the physical Hilbert
space. A sector need not prescribe any of the other rotations.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Charges
open Occupation
abbrev Observable := LinearPMap ℂ (↥fixed) (↥fixed)

def angle (i : ℕ) (δ : ℝ) (j : ℕ) := if j = i then δ else 0

def Has (i : ℕ) (q : ℝ) (x : fixed) : Prop :=
  ∀ δ : ℝ, rotate (angle i δ) x.val = phase (q*δ) • x.val

/-- Opposite charges in ratio j+1 to i+1. The frequencies themselves
are fixed by the circle and do not use either area parameter. -/
def selected (i j : ℕ) (x : fixed) : Prop :=
  Has i (freq j) x ∧ Has j (-freq i) x

def levels (T : Observable) : Set ℝ := {e | IsEigenvalue T (e:ℂ)}

def sector (T : Observable) (i j : ℕ) : Set ℝ :=
  {e | ∃ x : fixed, x ≠ 0 ∧ (x,(e:ℂ) • x) ∈ T.graph ∧ selected i j x}

theorem mode_rotation (w : Pattern) (i : ℕ) (δ : ℝ) :
    rotate (angle i δ) (vector w) = phase (Circular.charge (w i)*δ) • vector w := by
  have e : Position₂.rotated (angle i δ) (word w) =
      fill (word w) i (phase (Circular.charge (w i)*δ) • (word w).val i) := by
    apply Subtype.ext
    funext j
    by_cases h : j = i
    · subst j
      simp only [Position₂.rotated,angle,word,fill,if_true,Circular.rotate]
    · simp only [Position₂.rotated,angle,fill,if_neg h,R_zero]
  rw [vector,rotate_ket,e,←slot_apply,map_smul,slot_apply,fill_self]

theorem basis_charge {A : Prescription} (h : Strict A) (w : Balanced) (i : ℕ) :
    Has i (Circular.charge (w.val i)) (h.eigenbasis w) := by
  intro δ
  rw [h.eigenbasis_apply,h.physicalBasis_apply,h.commutes]
  change h.changeBasis (rotate _ (vector w.val)) = _ • h.changeBasis (vector w.val)
  rw [mode_rotation,map_smul]

theorem compatible {i : ℕ} {p q : ℝ} {x y : fixed}
    (hx : Has i p x) (hy : Has i q y) (he : ⟪x,y⟫_ℂ ≠ 0) : p = q := by
  by_contra hp
  let δ := Real.pi / (q-p)
  have e := (rotate (angle i δ)).inner_map_map x.val y.val
  rw [hx,hy,inner_smul_left,inner_smul_right,←mul_assoc] at e
  have ha : conj (phase (p*δ)) * phase (q*δ) = -1 := by
    have hph : conj (phase (p*δ)) = phase (-(p*δ)) := phase_star _
    rw [hph,←phase_add,show -(p*δ)+q*δ = (q-p)*δ by ring,mul_div_cancel₀ _
      (sub_ne_zero.mpr (Ne.symm hp)),phase,Complex.exp_pi_mul_I]
  rw [ha,neg_one_mul] at e
  apply he
  change ⟪x.val,y.val⟫_ℂ = 0
  linear_combination (-1/2:ℂ) * e

theorem sector_iff {A : Prescription} (h : Strict A) (i j : ℕ) (e : ℝ) :
    e ∈ sector A.metricMean i j ↔
      ∃ w : Balanced, e = eigenvalue A w ∧ Circular.charge (w.val i) = freq j ∧
        Circular.charge (w.val j) = -freq i := by
  constructor
  · rintro ⟨x,hx,hg,hi,hj⟩
    obtain ⟨w,hw⟩ : ∃ w, ⟪h.eigenbasis w,x⟫_ℂ ≠ 0 := by
      by_contra! hn
      exact hx (Coordinates.ext h.eigenbasis fun w => (hn w).trans (inner_zero_right _).symm)
    refine ⟨w,?_,compatible (basis_charge h w i) hi hw,compatible (basis_charge h w j) hj hw⟩
    have he := (h.metric_coefficients _ _).mp hg w
    rw [inner_smul_right] at he
    exact Complex.ofReal_injective (mul_right_cancel₀ hw he)
  · rintro ⟨w,rfl,hi,hj⟩
    exact ⟨h.eigenbasis w,norm_ne_zero_iff.mp (by rw [h.eigenbasis.orthonormal.1]; exact one_ne_zero),
      h.eigen_graph w,hi ▸ basis_charge h w i,hj ▸ basis_charge h w j⟩

#print axioms basis_charge
#print axioms compatible
#print axioms sector_iff
end Charges
end ADM.Gowdy.Operator.Spectrum
