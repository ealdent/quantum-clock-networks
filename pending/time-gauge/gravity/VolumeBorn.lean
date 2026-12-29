import ClockPOVM
import VolumeObserve
import ConeRead

/-! # The normalized tensor law is a conditional Born probability

We use the positive conserved-charge sector and its complex L² completion.
For fixed log volume, the observation is contractive with an explicit
failure effect. All measurable events have the stated conditional law.
-/
noncomputable section
namespace ADM.Cone.Volume
open KG KG.Observe KG.Observe.Measurement MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 920000

variable {v κ q V : ℝ} {g : ℝ → ℂ} {Ψ : Field} {S : Set ℝ}

def preparation (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g)
    (sg : HasCompactSupport g) : KG.State v (U κ q) κ :=
  ⟨_,evolve_selected hv (U_c1 κ q) κ hg sg⟩

def prepared (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) : H :=
  position 0 (preparation hv κ q hg sg)

theorem prepared_ae (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) :
    ⇑(prepared hv κ q hg sg) =ᵐ[volume] g := by
  filter_upwards [position_ae 0 (preparation hv κ q hg sg)] with x h
  exact h.trans (evolution_trace v (U_c1 κ q) hg (initialVelocity_c1 κ hg) x)

def adjust (κ s : ℝ) := gain κ s / Real.exp (s/2)

theorem adjust_pos (κ s : ℝ) : 0 < adjust κ s :=
  div_pos (gain_pos _ _) (Real.exp_pos _)

theorem observation_ae (hv : v ≠ 0) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (sg : HasCompactSupport g) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V) :
    ⇑(observe hv hq κ (Real.log V) (prepared hv κ q hg sg)) =ᵐ[volume]
      fun x => (adjust κ (Real.log V) : ℂ) * slice Ψ V x := by
  rw [prepared,observe_position,slice_data hv hg hp hi hV]
  filter_upwards [Lp.coeFn_smul (gain κ (Real.log V) : ℂ)
    (position (Real.log V) (preparation hv κ q hg sg)),
    position_ae (Real.log V) (preparation hv κ q hg sg)] with x hs hx
  rw [hs,Pi.smul_apply,smul_eq_mul,hx]
  dsimp only [adjust,preparation]
  rw [Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

theorem observed_mass (hv : v ≠ 0) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (sg : HasCompactSupport g) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (hV : 0 < V)
    (hS : MeasurableSet S) :
    (⟪prepared hv κ q hg sg,effect (observe hv hq κ (Real.log V)) hS
      (prepared hv κ q hg sg)⟫_ℂ).re =
      adjust κ (Real.log V)^2 * ∫ x in S, ‖slice Ψ V x‖^2 := by
  rw [born,Complex.ofReal_re,project_square,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (observation_ae hv hq hg sg hp hi hV)] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (adjust_pos _ _),mul_pow]

def conditional (B : H →L[ℂ] H) (w : H) (hS : MeasurableSet S) :=
  (⟪w,effect B hS w⟫_ℂ).re / (⟪w,effect B MeasurableSet.univ w⟫_ℂ).re

theorem born_position (hv : v ≠ 0) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (sg : HasCompactSupport g) (hne : g ≠ 0) (hp : Physical v κ q Ψ)
    (hi : Starts κ g Ψ) (hV : 0 < V) (hS : MeasurableSet S) :
    conditional (observe hv hq κ (Real.log V)) (prepared hv κ q hg sg) hS =
      (Read.position (slice Ψ V)).real S := by
  obtain ⟨hc,hs⟩ := slice_regular hv hg sg hp hi hV
  have h := mass_pos hc hs (slice_edge hv hg (RightEdge.of_compact sg hne) hp hi hV)
  rw [conditional,observed_mass hv hq hg sg hp hi hV,observed_mass hv hq hg sg hp hi hV,
    setIntegral_univ,mul_div_mul_left _ _ (pow_ne_zero 2 (adjust_pos _ _).ne'),
    measureReal_def,Read.position_apply hc hs h hS,ENNReal.toReal_ofReal
      (div_nonneg (integral_nonneg fun _ => sq_nonneg _) h.le)]
  rfl

theorem born_reading (hv : 0 < v) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (sg : HasCompactSupport g) (hne : g ≠ 0) (hpos : Sign.Positive g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) :
    InjOn (fun V r => conditional (observe hv.ne' hq κ (Real.log V))
      (prepared hv.ne' κ q hg sg) (measurableSet_Ioi (a := r))) (Ioi 0) := by
  have e (t : ℝ) (ht : 0 < t) (r : ℝ) :
      conditional (observe hv.ne' hq κ (Real.log t))
        (prepared hv.ne' κ q hg sg) (measurableSet_Ioi (a := r)) = tail (slice Ψ t) r := by
    obtain ⟨hc,hs⟩ := slice_regular hv.ne' hg sg hp hi ht
    have h := mass_pos hc hs (slice_edge hv.ne' hg (RightEdge.of_compact sg hne) hp hi ht)
    rw [born_position hv.ne' hq hg sg hne hp hi ht,Read.position_tail hc hs h]
  intro V hV W hW he
  apply tail_injective hv hq hg sg hne hpos hp hi hV hW
  funext r
  exact (e V hV r).symm.trans ((congrFun he r).trans (e W hW r))

#print axioms prepared_ae
#print axioms observation_ae
#print axioms observed_mass
#print axioms born_position
#print axioms born_reading
end ADM.Cone.Volume
