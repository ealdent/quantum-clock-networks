import TorusSharpHeisenberg

/-! # The initial centered vector is transported with vanishing absolute error -/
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

open Osgood (UniformZero Propagates)
open AntiWick.Infinite.Packet (Initialized)
variable {L : ℝ → Op D} {d f : ℝ → ℝ} {V : ℝ → Detector}
  {γ : ℝ → Input} {ψ : ℝ → ↥neutral} {Y : ℝ → ℝ → ↥neutral}

def Along (L : ℝ → Op D) (d : ℝ → ℝ) (X Y : ℝ → ℝ → ↥neutral) : Prop :=
  ∀ h > 0, ∀ t, Scaled (L h) (d h) (X h t) (Y h t)

def Concentrates (T : ℝ) (f : ℝ → ℝ) (X Y : ℝ → ℝ → ↥neutral) :=
  UniformZero (𝓝[>] 0) T (fun h t => ‖Y h t - (f t:ℂ) • X h t‖)

def Residual (T : ℝ) (f : ℝ → ℝ) (A : ℝ → Path ↥neutral)
    (ψ : ℝ → ↥neutral) (Y : ℝ → ℝ → ↥neutral) :=
  UniformZero (𝓝[>] 0) T (fun h t =>
    ‖Y h t - (f t:ℂ) • (A h).U h⁻¹ 0 t (ψ h) -
      (A h).U h⁻¹ 0 t (Y h 0 - (f 0:ℂ) • ψ h)‖)

/-- No initial moment bound. Even a large error vector is carried by the
same propagator, with vanishing absolute correction at physical scale. -/
theorem residual (hT : 0 ≤ T)
    (he : ∀ h > 0, Evolves (path β ρ w h) h⁻¹ (L h) (d h) (rate V h))
    (hd : ∀ t, |t| ≤ T → DifferentiableAt ℝ f t)
    (hv : UniformZero (𝓝[>] 0) T (fun h t =>
      ‖rate V h t (packetState β ρ w ψ h t) -
        Complex.ofReal (deriv f t) • packetState β ρ w ψ h t‖))
    (hy : Along L d (packetState β ρ w ψ) Y) :
    Residual T f (path β ρ w) ψ Y := by
  intro δ hδ
  let b := δ / (T+1)
  have hb : 0 < b := by unfold b; positivity
  have hb' : T*b < δ := by
    unfold b
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hδ]
  filter_upwards [self_mem_nhdsWithin,hv b hb] with h hh hsmall t ht
  change 0 < h at hh
  have ht' : ∀ r ∈ uIcc 0 t, |r| ≤ T :=
    fun r hr => abs_le.mpr (uIcc_subset_Icc
      (show (0:ℝ) ∈ Icc (-T) T from ⟨neg_nonpos.mpr hT,hT⟩) (abs_le.mp ht) hr)
  let A := path β ρ w h
  have hY : ∀ t, Scaled (L h) (d h) (A.U h⁻¹ 0 t (ψ h)) (Y h t) := by
    intro t
    unfold A
    rw [U_eq_packet β ρ w hh]
    exact hy h hh t
  rw [abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (center_difference A h⁻¹ 0 (ψ h)
    (Y:=Y h) (Z:=fun r => rate V h r (A.U h⁻¹ 0 r (ψ h)))
    ((he h hh).strong hY) f t b (fun r hr => hd _ (ht' r hr)) ?_) ?_
  · intro r hr
    unfold A
    simp only [U_eq_packet β ρ w hh]
    exact (lt_of_abs_lt (hsmall r (ht' r hr))).le
  · rw [sub_zero]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht hb.le) hb'

theorem residual_iff (hT : 0 ≤ T) (hs : Residual T f (path β ρ w) ψ Y) :
    Concentrates T f (packetState β ρ w ψ) Y ↔
      Tendsto (fun h => ‖Y h 0 - (f 0:ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hc
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin,hc δ hδ] with h hh he
    have hr := he 0 (by simpa only [abs_zero] using hT)
    rw [← U_eq_packet β ρ w (show 0 < h from hh) ψ 0,
      TorusUnitary.Path.U_self,ContinuousLinearMap.one_apply] at hr
    rwa [Real.dist_eq,sub_zero]
  · intro hc δ hδ
    have hd := half_pos hδ
    filter_upwards [self_mem_nhdsWithin,hs _ hd,hc.eventually (gt_mem_nhds hd)]
      with h hh he h₀ t ht
    rw [abs_of_nonneg (norm_nonneg _),← U_eq_packet β ρ w (show 0 < h from hh) ψ]
    refine lt_of_le_of_lt (norm_le_norm_sub_add _
      ((path β ρ w h).U h⁻¹ 0 t (Y h 0 - (f 0:ℂ) • ψ h))) ?_
    rw [TorusUnitary.Path.U_norm]
    exact (add_lt_add (lt_of_abs_lt (he t ht)) h₀).trans_eq (add_halves _)

#print axioms residual
#print axioms residual_iff

end ADM.Quantum.Sharp.Free
