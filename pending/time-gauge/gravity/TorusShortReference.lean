import TorusShortSeparation
import TorusShortLower
import TorusShearPacket

/-! # The limiting pair of probabilities depends only on the energy gap -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open TorusRead (probability probability_stable balanced balanced_unit)
open AntiWick.Infinite.Packet (vacuum_localized)
variable {A : Family} {α : Labels} {L K κ ν : ℝ} {q : ℝ → ↥neutral}

abbrev ground : ℝ → ↥neutral := fun _ => vacuum

def first (A : Family) (κ s : ℝ) (q : ℝ → ↥neutral) :=
  scan A κ s (plus ground q) (plus ground q)

def quarter (A : Family) (κ s : ℝ) (q : ℝ → ↥neutral) :=
  scan A κ s (quad ground q) (plus ground q)

def reference (ν v : ℝ) : Bool → ℝ
  | false => fringe ν v
  | true => second ν v

def pair (A : Family) (κ s : ℝ) (q : ℝ → ↥neutral) (h v : ℝ) : Bool → ℝ
  | false => first A κ s q h v
  | true => quarter A κ s q h v

theorem quadrature_formula {x y : ↥neutral} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : ⟪x,y⟫_ℂ = 0) {w : ℂ} (hw : ‖w‖ = 1) (κ L v : ℝ) :
    probability (balanced x y Complex.I) (w • balanced x y (phasor κ L v)) =
      second (κ*L) v := by
  let z := phasor κ L v
  have he : ⟪balanced x y Complex.I,w • balanced x y z⟫_ℂ =
      ⟪balanced x y 1,w • balanced x y (conj Complex.I*z)⟫_ℂ := by
    rw [← mix_factor,detect hx hy ho,inner_smul_right,balanced_inner hx hy ho]
    ring
  have hn : ‖conj Complex.I*z‖ = 1 := by
    rw [norm_mul,Complex.norm_conj,Complex.norm_I,one_mul,phasor_norm]
  have hm : z = Complex.exp (((-(κ*L*v) : ℝ):ℂ)*Complex.I) := by
    unfold z phasor; congr 1; push_cast; ring
  change probability (balanced x y Complex.I) (w • balanced x y z) = _
  rw [probability,he,← probability,coherent_probability hx hy ho hw hn,Complex.conj_I,
    neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,hm,Complex.exp_ofReal_mul_I_im,Real.sin_neg]
  rfl

def ReferenceLimit (A : Family) (κ s ν : ℝ) (q : ℝ → ↥neutral) :=
  ∀ D ≥ 0, ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D,
    ‖pair A κ s q h v - reference ν v‖ ≤ ε

theorem reference_limit (ha : Stable A s) (hl : Center A s 0 L) (hk : Center A s α K)
    (hq : Localized α q) (ho : ∀ h > 0, ⟪vacuum,q h⟫_ℂ = 0) (κ : ℝ) :
    ReferenceLimit A κ s (κ*(K-L)) q := by
  intro D hD ε he
  have hd : 0 < ε/4 := by positivity
  filter_upwards [self_mem_nhdsWithin,local_phase ha hl vacuum_localized κ D hD _ hd,
    local_phase ha hk hq κ D hD _ hd,interference ha hl hk vacuum_localized hq ho κ D hD ε he]
    with h hh h1 h2 h3 v hv
  apply (pi_norm_le_iff_of_nonneg he.le).mpr
  rintro (_|_) <;> rw [Pi.sub_apply,Real.norm_eq_abs]
  · exact h3 v hv
  have hq' := hq.unit h hh
  have h0 := ho _ hh
  have hu : ‖quad ground q h‖ = 1 := balanced_unit vacuum_unit hq' h0 Complex.norm_I
  have hx : ‖propagator A κ s h v (plus ground q h)‖ = 1 := by
    rw [propagator,Path.U_norm]; exact balanced_unit vacuum_unit hq' h0 norm_one
  have hy : ‖phasor κ L v • balanced vacuum (q h) (phasor κ (K-L) v)‖ = 1 := by
    rw [norm_smul,phasor_norm,one_mul]
    exact balanced_unit vacuum_unit hq' h0 (phasor_norm _ _ _)
  have hm := (probability_stable hu hx hy).trans (mul_le_mul_of_nonneg_left
    (approximate_balanced _ (h1 v hv) (h2 v hv)) zero_le_two)
  unfold quad ground at hm
  rw [quadrature_formula vacuum_unit hq' h0 (phasor_norm _ _ _)] at hm
  exact hm.trans_eq (by ring)

#print axioms quadrature_formula
#print axioms reference_limit

end ADM.Quantum.TorusAtlas.Clip.Short
