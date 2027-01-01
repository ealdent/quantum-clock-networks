import TorusSharpExcess

/-! # A sharp launch from localization and one occupation sum -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open MeasureTheory
open AntiWick.Infinite (AllMode AllOcc law analyze diagonal_integrable)
open AntiWick.Infinite.Packet (husimi scaled scaled_measurable scaled_bound)
variable {α : Labels}

theorem NoExcess.centered (hp : Localized α ψ) (hn : NoExcess α ψ) (i : Fin 5) :
    Tendsto (fun h => moment i h (α (mode i)) (ψ h)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hn.2 (δ/8) (by positivity),
    (score_sum hp).eventually (lt_mem_nhds (show targetEnergy α-δ/8 < targetEnergy α by linarith)),
    h0.eventually (gt_mem_nhds (show 0 < δ/40 by positivity))] with h hh hu hv hw
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (moment_nonneg _ _ _ _)]
  change targetEnergy α-δ/8 < ∑ j : Fin 5, husimi (ψ h) h (score j (α (mode j))) at hv
  linarith only [hd,excess_bound hh (hp.unit h hh) (hn.1 h hh) α i,hu,hv,show h < δ/40 from hw]

private theorem small_error {f g : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hb : ∀ h > 0, d * (g h)^2 ≤ f h) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds
    (by positivity : 0 < d*δ^2))] with h hh he
  rw [Real.dist_eq,sub_zero]
  apply lt_of_pow_lt_pow_left₀ 2 hδ.le
  rw [sq_abs]
  exact lt_of_mul_lt_mul_left ((hb h hh).trans_lt he) hd.le

theorem NoExcess.launch (hp : Localized (label β ρ γ 0) ψ)
    (hn : NoExcess (label β ρ γ 0) ψ) (i : Fin 5) :
    ∃ y z : ℝ → ↥neutral, (∀ h > 0,
      Scaled (Q i) (positionScale ρ h) (ψ h) (y h) ∧
      Scaled (P h i) (positionScale ρ h)⁻¹ (ψ h) (z h)) ∧
      Tendsto (fun h => ‖y h - ((γ 0).2.1.1 i:ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => ‖z h - ((γ 0).2.2.1 i:ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) := by
  choose! qr pr hv hw using fun h (hh : 0 < h) => graph_of_count hh (hn.1 h hh i)
  let y := fun h => (positionScale ρ h : ℂ) • qr h
  let z := fun h => (((positionScale ρ h)⁻¹ : ℝ):ℂ) • pr h
  have hq (h : ℝ) (hh : 0 < h) :
      Scaled (Q i) (positionScale ρ h) (ψ h) (y h) :=
    (scaled_iff (scale_pos ρ hh).ne').mpr ⟨_,hv h hh,rfl⟩
  have hm (h : ℝ) (hh : 0 < h) :
      Scaled (P h i) (positionScale ρ h)⁻¹ (ψ h) (z h) :=
    (scaled_iff (inv_ne_zero (scale_pos ρ hh).ne')).mpr ⟨_,hw h hh,rfl⟩
  have hr := ρ.property
  refine ⟨y,z,fun h hh => ⟨hq h hh,hm h hh⟩,
    small_error (by positivity : 0 < ρ.val^2/2) (hn.centered hp i) ?_,
    small_error (by positivity : 0 < 1/(2*ρ.val^2)) (hn.centered hp i) ?_⟩
  all_goals
    intro h hh
    rw [moment,husimi_label,(husimi_exact hh (hp.unit h hh) (hq h hh) (hm h hh) _ _).2]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    first | exact le_add_of_nonneg_right (by positivity) | exact le_add_of_nonneg_left (by positivity)

#print axioms NoExcess.centered
#print axioms NoExcess.launch

end ADM.Quantum.Sharp.Free
