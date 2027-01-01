import TorusDefectCylinder
import TorusDefectVacuum

/-! # The clock propagator preserves the charge sectors uniformly in the cutoff -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (End)
open AntiWick.Infinite.Packet.Charge (ball)
open Short (Section choosePath)

theorem Regular.motion (j : I) (ha : Window u a)
    (b : ℝ → ScaleTT.Frame) (ρ : ℝ → TorusQuantum.Width) (J : ℝ → Section)
    (κ r t : ℝ → ℝ) {T : ℝ}
    (ht : ∀ᶠ h in 𝓝[>] (0:ℝ), |κ h| * |t h-r h| ≤ T) :
    Regular j (fun h => (evolution (b h) (ρ h) ha (J h)).U (κ h/h) (r h) (t h)) := by
  refine ⟨⟨1,Eventually.of_forall fun h => Path.U_norm_le ..⟩,fun θ => ?_⟩
  obtain ⟨L,hL⟩ := weak_bound ha
  rw [Metric.tendsto_nhds]
  intro ε he
  have hlim : Tendsto (fun R : ℝ => 2*a*L*|θ| * T/R^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  obtain ⟨R,hR,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (gt_mem_nhds he))).exists
  filter_upwards [large_sections.eventually (eventually_ge_atTop (ball R)),
    small_h.eventually self_mem_nhdsWithin,small_h.eventually ht] with p hs hh hp
  unfold deviation
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by exact norm_nonneg (_ : End))]
  refine lt_of_le_of_lt ((evolution_bound ha hL hR hs (b p.2) (ρ p.2) (J p.2)
    j (κ p.2) θ (r p.2) (t p.2) hh).trans ?_) hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show 2*a*L * |κ p.2| * |θ| * |t p.2 - r p.2| =
    2*a*L*|θ| * (|κ p.2| * |t p.2 - r p.2|) by ring]
  have h0 := ha.pos
  have h1 := hL.1
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem Regular.clock (j : I) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)
    (J : ℝ → Section) (r t : ℝ) :
    Regular j (fun h => (choosePath b ρ ha J h).U ((-4/c)/h) r t) := by
  have eq (h : ℝ) : choosePath b ρ ha J h = evolution (Short.frame b h) ρ ha (J h) := by
    unfold choosePath
    cases J h <;> rfl
  simp_rw [eq]
  exact Regular.motion j ha _ _ _ (fun _ => -4/c) (fun _ => r) (fun _ => t)
    (T:=|(-4/c)| * |t-r|) (Eventually.of_forall fun _ => le_rfl)

#print axioms Regular.motion
#print axioms Regular.clock

end ADM.Quantum.TorusAtlas.Clip.Defect
