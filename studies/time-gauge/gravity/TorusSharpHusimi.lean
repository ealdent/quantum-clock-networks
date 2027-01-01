import TorusSharpHusimiTracks

/-! # An integrated bound for all five shear pairs on one sample -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral law momentum analyze)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open Motion (Input label)
open Osgood (UniformZero packetState)
open AntiWick.Infinite.Packet (Initialized scaled_measurable scaled_bound)
open AntiWick.Infinite (diagonal_integrable)
open Motion.Moving (Segment Corresponds)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)

variable {X : ℝ → ℝ → ↥neutral} {T : ℝ} {γ : ℝ → Input} {ρ : TorusQuantum.Width}

namespace Husimi

/-- Squared Euclidean error of the five jointly observed complex slots in
    the physical label, with both quadratures in their fixed width units. -/
def loss (α z : Labels) := ∑ i : Fin 5, ‖z (mode i) - α (mode i)‖ ^ 2

/-- The error event tests the ordinary coordinate reconstructions of all
five shear pairs, in a fixed positive weighted Euclidean norm. -/
theorem loss_coordinates (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (γ : ℝ → Input)
    (t : ℝ) (z : Labels) :
    loss (label β ρ γ t) z = ∑ i : Fin 5,
      (ρ.val^2/2 * (Osgood.shearX ρ (z (mode i)) - (γ t).2.1.1 i)^2 +
      1/(2*ρ.val^2) * (Osgood.shearP ρ (z (mode i)) - (γ t).2.2.1 i)^2) := by
  unfold loss
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := z (mode i) - label β ρ γ t (mode i)
  have hq : Osgood.shearX ρ v = Osgood.shearX ρ (z (mode i)) - (γ t).2.1.1 i := by
    unfold v
    rw [map_sub,label,mode,Osgood.shearX_canonical]
  have hp : Osgood.shearP ρ v = Osgood.shearP ρ (z (mode i)) - (γ t).2.2.1 i := by
    unfold v
    rw [map_sub,label,mode,Osgood.shearP_canonical]
  rw [← hq,← hp]
  change ‖v‖^2 = _
  simp only [Osgood.shearX,Osgood.shearP,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Complex.reCLM_apply,Complex.imCLM_apply,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hr := ρ.property
  field_simp

def miss (α : Labels) (δ : ℝ) (z : Labels) : ℝ := if δ^2 ≤ loss α z then 1 else 0

theorem loss_continuous (α : Labels) : Continuous (loss α) := by
  unfold loss
  fun_prop

theorem miss_measurable (α : Labels) (δ : ℝ) : Measurable (miss α δ) :=
  Measurable.ite (measurableSet_le measurable_const (loss_continuous α).measurable)
    measurable_const measurable_const

theorem miss_bound (α : Labels) (δ : ℝ) (z : Labels) : |miss α δ z| ≤ 1 := by
  unfold miss
  split <;> norm_num

theorem miss_invariant (α : Labels) (δ : ℝ) (k : Fin 3) :
    AntiWick.Invariant (AntiWick.Infinite.component k) (miss α δ) := by
  intro t z
  simp [miss,loss,AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component,mode]

private theorem sum_density (α : Labels) (x : ↥neutral) (h : ℝ) :
    (fun z => loss α (Real.sqrt h • z) * ‖analyze AllMode x.val z‖ ^ 2) =
      fun z => ∑ i : Fin 5, husimiError i h (α (mode i)) x z := by
  funext z
  simp only [loss,Finset.sum_mul,husimiError,Pi.smul_apply,Complex.real_smul]

theorem miss_le {α : Labels} {x : ↥neutral} {h : ℝ}
    (hi : ∀ i, Integrable (husimiError i h (α (mode i)) x) (law AllMode))
    (δ : ℝ) :
    0 ≤ AntiWick.Infinite.Packet.husimi x h (miss α δ) ∧
    δ^2 * AntiWick.Infinite.Packet.husimi x h (miss α δ) ≤ AntiWick.Infinite.Packet.husimi x h (loss α) := by
  have hm := diagonal_integrable (AntiWick.Infinite.Packet.scaled (miss α δ) h)
    (scaled_measurable (miss_measurable α δ) h) (scaled_bound (miss_bound α δ) h) x.val
  have hl : Integrable (fun z => loss α (Real.sqrt h • z) * ‖analyze AllMode x.val z‖ ^ 2)
      (law AllMode) := by
    rw [sum_density]
    exact integrable_finset_sum Finset.univ fun i _ => hi i
  constructor
  · apply integral_nonneg
    intro z
    apply mul_nonneg _ (sq_nonneg _)
    unfold miss
    split <;> norm_num
  · rw [AntiWick.Infinite.Packet.husimi,AntiWick.Infinite.Packet.husimi,← integral_const_mul]
    apply integral_mono (hm.const_mul _) hl
    intro z
    dsimp only [AntiWick.Infinite.Packet.scaled]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold miss
    split
    · simpa only [mul_one] using (by assumption : δ^2 ≤ loss α (Real.sqrt h • z))
    · rw [mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Husimi

theorem SharpTracks.husimi_joint (ht : SharpTracks T γ ρ X)
    (hx : ∀ h > 0, ∀ t, ‖X h t‖ = 1) (β : ScaleTT.Frame) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      AntiWick.Infinite.Packet.husimi (X h t) h (Husimi.loss (label β ρ γ t))) := by
  intro ε hε
  have he := eventually_all.mpr fun i => ht.husimi hx β i (ε/5) (by positivity)
  filter_upwards [he,self_mem_nhdsWithin] with h he' hh
  change 0 < h at hh
  intro t ht'
  rw [AntiWick.Infinite.Packet.husimi,Husimi.sum_density,integral_finset_sum Finset.univ
    (fun i _ => ht.husimi_integrable β i hh t)]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ < ∑ _i : Fin 5, ε / 5 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun i _ => he' i t ht'
    _ = ε := by simp; ring

theorem SharpTracks.husimi_tail (ht : SharpTracks T γ ρ X)
    (hx : ∀ h > 0, ∀ t, ‖X h t‖ = 1) (β : ScaleTT.Frame) {δ : ℝ} (hd : 0 < δ) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      AntiWick.Infinite.Packet.husimi (X h t) h (Husimi.miss (label β ρ γ t) δ)) := by
  intro ε hε
  filter_upwards [ht.husimi_joint hx β (δ^2*ε) (by positivity),self_mem_nhdsWithin] with h he hh
  change 0 < h at hh
  intro t ht'
  obtain ⟨hn,hb⟩ := Husimi.miss_le (α := label β ρ γ t)
    (fun i => ht.husimi_integrable β i hh t) δ
  rw [abs_of_nonneg hn]
  exact lt_of_mul_lt_mul_left (hb.trans_lt ((le_abs_self _).trans_lt (he t ht'))) (sq_nonneg _)

variable {β : ScaleTT.Frame} {s c a ε : ℝ} {u : Atlas s c} {w : Window u a}
  {ψ : ℝ → ↥neutral}

/-- One common test event for all ten real shear coordinates under exact
    evolution of the initialized family. No independence assumption. -/
theorem moving_husimi_tail (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (hi : Initialized (label β ρ γ 0) ψ) {δ : ℝ} (hd : 0 < δ) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      AntiWick.Infinite.Packet.husimi (packetState β ρ w ψ h t) h (Husimi.miss (label β ρ γ t) δ)) :=
  (sharp_tracks q hc hi).husimi_tail
    (fun _ hh t => Osgood.packetState_norm (α := label β ρ γ) hi.localized hh t) β hd

#print axioms Husimi.loss_coordinates
#print axioms Husimi.miss_invariant
#print axioms Husimi.miss_le
#print axioms SharpTracks.husimi_joint
#print axioms moving_husimi_tail

end ADM.Quantum.Sharp.Free
