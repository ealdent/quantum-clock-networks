import TorusSharpLaunchMean

/-! # Recovering all individual number means -/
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

theorem moment_triangle (hh : 0 < h) (hx : ‖x‖ = 1)
    (hn : Summable (countWeight i x)) (z : ℂ) :
    |Real.sqrt (moment i h 0 x) - ‖z‖| ≤ Real.sqrt (moment i h z x) := by
  obtain ⟨q,p,hq,hp⟩ := graph_of_count hh hn
  have he := fun w => (Husimi.integrated hh.ne' hq hp w).2
  rw [moment,moment,he,he,map_zero,zero_smul,sub_zero,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  simpa only [norm_smul,RCLike.norm_conj,hx,mul_one] using
    abs_norm_sub_norm_le ((Real.sqrt h:ℂ) • Husimi.creator h q p) (conj z • x)

theorem count_limit (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hn : ∀ h > 0, Summable (countWeight i (ψ h))) {z : ℂ}
    (hc : Tendsto (fun h => moment i h z (ψ h)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => h * ∑' μ, countWeight i (ψ h) μ) (𝓝[>] 0) (𝓝 (‖z‖^2)) := by
  have hm : Tendsto (fun h => Real.sqrt (moment i h 0 (ψ h))) (𝓝[>] 0) (𝓝 ‖z‖) := by
    have ht := hc.sqrt
    rw [Real.sqrt_zero] at ht
    rw [Metric.tendsto_nhds]
    intro δ hd
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hd)] with h hh he
    rw [Real.dist_eq]
    exact (moment_triangle hh (hu h hh) (hn h hh) z).trans_lt he
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := (hm.pow 2).sub h0
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [Real.sq_sqrt (moment_nonneg _ _ _ _),moment,(husimi_count hh (hu h hh) (hn h hh)).2]
  ring

theorem NoExcess.exact (hp : Localized α ψ) (hn : NoExcess α ψ) :
    Tendsto (fun h => shearEnergy h (ψ h)) (𝓝[>] 0) (𝓝 (targetEnergy α)) :=
  tendsto_finset_sum _ (fun i _ => count_limit hp.unit (fun h hh => hn.1 h hh i) (hn.centered hp i))

theorem exact_iff (hp : Localized α ψ) (hf : NumberFinite ψ) :
    NoExcess α ψ ↔ Tendsto (fun h => shearEnergy h (ψ h)) (𝓝[>] 0) (𝓝 (targetEnergy α)) :=
  ⟨fun hn => hn.exact hp,fun hl => ⟨hf,fun _ hd => hl.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hd))⟩⟩
#print axioms moment_triangle
#print axioms count_limit
#print axioms NoExcess.exact
#print axioms exact_iff

end ADM.Quantum.Sharp.Free
