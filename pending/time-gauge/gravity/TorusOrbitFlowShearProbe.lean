import TorusOrbitFlowHamilton
import TorusAtlasUnits

/-! # Smooth bounded replacements of the five uncharged shear coordinates -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}


theorem shear_clip_cap (hr : 0 < r) : ∃ M : ℝ, JetCap univ (single r) M 1 := by
  have hh : ProfileReduction (single r) := by
    refine ProfileReduction.radial (Q:=fun x : ℝ => x^2 / r^2) (by fun_prop) ?_ r hr.le ?_
    · intro k y
      simp only [smul_eq_mul,mul_pow,mul_div_assoc]
    · intro y hy
      rw [Real.norm_eq_abs]
      refine le_of_sq_le_sq ?_ hr.le
      rw [sq_abs]
      simpa only [one_mul] using (div_le_iff₀ (pow_pos hr 2)).mp hy
  have hc : ContDiff ℝ 2 (single r) := by
    have h : ContDiff ℝ 2 (fun x : ℝ => x^2 / r^2) := (contDiff_id.pow 2).div_const _
    exact (((TorusAtlas.Clip.factor_smooth.of_le (WithTop.coe_le_coe.mpr
      (le_top : (2 : ℕ∞) ≤ ⊤))).comp h).mul contDiff_id)
  obtain ⟨M,hM⟩ := hh.bounded hc
  refine ⟨M,(norm_nonneg _).trans (hM 0).1,zero_le_one,fun _ _ => hc.contDiffAt,?_,?_⟩
  · exact fun z _ => by simpa only [mul_one] using (hM z).1
  · exact fun z _ => by simpa only [one_pow,mul_one] using (hM z).2

abbrev TestMode := Mode (∅ : Finset Site)

def shearProbe (hr : 0 < r) (g : Fin 5) (L : ℂ →L[ℝ] ℝ) : Probe TestMode where
  value z := single r (L (z (.inl g)))
  measurable := ((TorusAtlas.Clip.single_cont r).comp
    (L.continuous.comp (continuous_apply _))).measurable
  cap := r
  bounded _ := single_le hr _

theorem shearProbe_smooth (hr : 0 < r) (g : Fin 5) (L : ℂ →L[ℝ] ℝ) :
    BddTwo (shearProbe hr g L) := by
  obtain ⟨M,hM⟩ := shear_clip_cap hr
  let E := L.comp (ContinuousLinearMap.proj (.inl g) : (TestMode → ℂ) →L[ℝ] ℂ)
  have h := (JetCap.clm Complex.ofRealCLM).comp (hM.comp (JetCap.clm E))
  exact JetCap.probe h

def shearDetector (hr : 0 < r) (g : Fin 5) (L : ℂ →L[ℝ] ℝ) : Detector where
  value z := single r (L (z (.inl g)))
  measurable := (TorusAtlas.Clip.single_cont r).measurable.comp
    (L.continuous.measurable.comp (measurable_pi_apply _))
  cap := r
  bounded _ := single_le hr _
  invariant i t z := by
    simp [turn,Bargmann.phase,AntiWick.Infinite.component]

theorem shearDetector_lifts (hr : 0 < r) (g : Fin 5) (L : ℂ →L[ℝ] ℝ) :
    (shearDetector hr g L).Lifts (embed ∅) (shearProbe hr g L) :=
  fun _ => rfl

theorem shear_clip_eq (hr : 0 < r) {b : ℝ} (hb : |b| < r/2) :
    single r b = b := by
  have e := pow_le_pow_left₀ (abs_nonneg b) hb.le 2
  rw [sq_abs] at e
  exact identity_on hr (by linarith : b^2 ≤ r^2/4) _

theorem real_quadrature {κ : Type} [DecidableEq κ] (H : Probe κ)
    (i : κ) (v : ℂ) (z : κ → ℂ) {b : ℝ}
    (h : HasDerivAt (fun l : ℝ => H.value (z + l • axis i v)) b 0) :
    quadrature 1 H i v z = b / Real.sqrt 2 := by
  have e := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h).deriv
  have hd : along (axis i v) H.env.val z = (b:ℂ) := e
  rw [quadrature,hd,Complex.ofReal_re,mul_one]

#print axioms shearProbe_smooth
#print axioms shearDetector_lifts
#print axioms real_quadrature
end ADM.Quantum.Osgood
