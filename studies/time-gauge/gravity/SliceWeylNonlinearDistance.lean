import SliceWeylNonlinearCross

/-! # Norm obstruction with arbitrary scalar phases and fixed local corrections -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Nonlinear
open Filter Set
open ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.AntiWick.Infinite (End)
open ADM.Quantum.Osgood.Pair (run run_norm run_zero run_diff Matched strong timeMeter reader_sa
  reader_norm signal_size)
open ADM.Quantum.Osgood.Pair.Sample (Hilbert signal signal_gap)
open ADM.Quantum.Osgood.Pair.Central (matrix_bound)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
variable {s c a ε δ h r t : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {K L : Set Hilbert} {x y : Hilbert}

open LatticeCharge (Site)
open ADM.Quantum.Osgood.Pair (level_limit)
open ADM.Quantum.Osgood.Pair.Central (Supported avoid reader_commute)

private theorem distance_bound (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {z : ℂ} (hz : ‖z‖ = 1)
    (h : ‖⟪x,y⟫_ℂ‖ < ε/2) : |‖x - z • y‖ - Real.sqrt 2| < ε := by
  have h₁ : |(⟪x,z • y⟫_ℂ).re| < ε/2 := (Complex.abs_re_le_norm _).trans_lt
    (by rw [inner_smul_right,norm_mul,hz,one_mul]; exact h)
  have h₂ : |‖x - z • y‖^2 - 2| < ε := by
    rw [norm_sub_sq (𝕜:=ℂ),hx,norm_smul,hz,hy,RCLike.re_to_complex,abs_lt]
    obtain ⟨ha,hb⟩ := abs_lt.mp h₁
    constructor <;> linarith only [ha,hb]
  have hs : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have hh : 1 ≤ |‖x - z • y‖ + Real.sqrt 2| :=
    (hs.trans (le_add_of_nonneg_left (norm_nonneg _))).trans (le_abs_self _)
  refine (le_mul_of_one_le_right (abs_nonneg _) hh).trans_lt ?_
  rw [← abs_mul,show (‖x - z • y‖ - Real.sqrt 2) * (‖x - z • y‖ + Real.sqrt 2) =
    ‖x - z • y‖^2 - (Real.sqrt 2)^2 by ring,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  exact h₂

theorem compact_distance (w : Window u a) (ρ : TorusQuantum.Width) (hK : IsCompact K)
    (hL : IsCompact L) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x ∈ K, ‖x‖ = 1 → ∀ y ∈ L, ‖y‖ = 1 →
      ∀ z : ℂ, ‖z‖ = 1 → |‖run β ρ w x h t - z • y‖ - Real.sqrt 2| < ε := by
  filter_upwards [compact_weak w ρ hK hL hd (half_pos he)]
    with h hh β hm t ht ha x hx hxu y hy hyu z hz
  exact distance_bound ((run_norm β ρ w x h t).trans hxu) hyu hz
    (by rw [norm_inner_symm]; exact hh β hm t ht ha x hx y hy)

/-- Corrections may depend on the input, frame, Planck scale and time. Only
the finite set of sites outside which they commute with pair units is fixed. -/
theorem local_distance (w : Window u a) (ρ : TorusQuantum.Width) (hK : IsCompact K)
    (hL : IsCompact L) (S : Finset Site) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x ∈ K, ‖x‖ = 1 → ∀ y ∈ L,
      ∀ A : End, ‖A‖ ≤ 1 → Supported S A → ‖A y‖ = 1 →
      ∀ z : ℂ, ‖z‖ = 1 → |‖run β ρ w x h t - z • A y‖ - Real.sqrt 2| < ε := by
  filter_upwards [compact_cross w ρ hK hL hd (half_pos he),level_limit.eventually (avoid S)]
    with h hh hs β hm t ht ha x hx hxu y hy A hA hS hu z hz
  have hc : Commute (timeMeter h) A := reader_commute hS
    (Disjoint.mono_left Finset.subset_union_left hs)
  exact distance_bound ((run_norm β ρ w x h t).trans hxu) hu hz
    (hh β hm t ht ha x hx y hy A hA hc)

theorem path_distance (w : Window u a) (ρ : TorusQuantum.Width) (hx : ‖x‖ = 1)
    {Y : ℝ → Hilbert} (hy : ContinuousOn Y (Icc (-a) a))
    (hu : ∀ t, |t| ≤ a → ‖Y t‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
        |‖run β ρ w x h t - z • Y t‖ - Real.sqrt 2| < ε := by
  filter_upwards [compact_distance w ρ (isCompact_singleton (x:=x))
    (isCompact_Icc.image_of_continuousOn hy) hd he] with h hh β hm t ht ha
  exact hh β hm t ht ha x (mem_singleton _) hx (Y t)
    (mem_image_of_mem _ (abs_le.mp ha)) (hu t ha)

theorem convergent_distance (w : Window u a) (ρ : TorusQuantum.Width) (hx : ‖x‖ = 1)
    {X : ℝ → Hilbert} (hX : Tendsto X (𝓝[>] 0) (𝓝 x))
    {Y : ℝ → Hilbert} (hy : ContinuousOn Y (Icc (-a) a))
    (hu : ∀ t, |t| ≤ a → ‖Y t‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
        |‖run β ρ w (X h) h t - z • Y t‖ - Real.sqrt 2| < ε := by
  filter_upwards [path_distance w ρ hx hy hu hd (half_pos he),
    Metric.tendsto_nhds.mp hX _ (half_pos he)] with h hh hx' β hm t ht ha z hz
  rw [dist_eq_norm] at hx'
  refine (abs_sub_le _ ‖run β ρ w x h t - z • Y t‖ _).trans_lt ?_
  refine (add_lt_add ((abs_norm_sub_norm_le _ _).trans_lt ?_)
    (hh β hm t ht ha z hz)).trans_eq (add_halves ε)
  rwa [sub_sub_sub_cancel_right,run_diff]

#print axioms compact_distance
#print axioms local_distance
#print axioms path_distance
#print axioms convergent_distance
end ADM.Slice.Tidal.Fock.Nonlinear
