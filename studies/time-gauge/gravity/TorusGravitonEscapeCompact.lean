import TorusGravitonEscapeWeak

/-! # Compact tests of the evolving neutral state vanish uniformly -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 700000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem compact_test (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (A : ↥neutral →L[ℂ] F) {K : Set F} (hK : IsCompact K)
    (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ y ∈ K, ‖⟪y,A (z • state β ρ w h t)⟫_ℂ‖ < ε := by
  have he : 0 < ε/2 / (‖A‖+1) := by positivity
  obtain ⟨R,_,hR,hcov⟩ := hK.finite_cover_balls he
  have hu := (eventually_all_finite hR).mpr (fun y _ =>
    weak_zero w ρ hm (A.adjoint y) hd (half_pos hε))
  filter_upwards [hu] with h hh t hδ ht z hz y hy
  obtain ⟨v,hv,hvy⟩ := mem_iUnion₂.mp (hcov hy)
  have hv' := Metric.mem_ball.mp hvy
  rw [dist_eq_norm,lt_div_iff₀ (by positivity : 0 < ‖A‖+1)] at hv'
  specialize hh v hv t hδ ht z hz
  rw [ContinuousLinearMap.adjoint_inner_left] at hh
  let x := z • state β ρ w h t
  have hx : ‖x‖ = 1 := phase_unit w ρ β h t hz
  have hA := A.le_opNorm x
  rw [hx,mul_one] at hA
  have hb := (norm_inner_le_norm (𝕜:=ℂ) (y-v) (A x)).trans
    (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
  rw [inner_sub_left] at hb
  refine (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add_of_le_of_lt hb hh).trans_le ?_)
  linarith only [hv',norm_nonneg (y-v)]

theorem compact_weak_zero (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    {K : Set ↥neutral} (hK : IsCompact K) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ y ∈ K, ‖⟪y,z • state β ρ w h t⟫_ℂ‖ < ε :=
  compact_test w ρ hm (1 : End) hK hd hε

theorem compact_zero (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (A : ↥neutral →L[ℂ] F) (hA : IsCompactOperator A) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      ‖A (z • state β ρ w h t)‖ < ε := by
  obtain ⟨K,hK,hAK⟩ := hA.image_closedBall_subset_compact 1
  filter_upwards [compact_test w ρ hm A hK hd (sq_pos_of_pos hε)] with h hh t hδ ht z hz
  let x := z • state β ρ w h t
  have hx : ‖x‖ = 1 := phase_unit w ρ β h t hz
  have hmem : A x ∈ K := hAK (mem_image_of_mem A (by
    rw [Metric.mem_closedBall,dist_zero_right,hx]))
  have hsq : ‖⟪A x,A x⟫_ℂ‖ < ε^2 := hh t hδ ht z hz _ hmem
  have hb := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_lt hsq
  rw [show (⟪A x,A x⟫_ℂ).re = ‖A x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at hb
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hb

#print axioms compact_test
#print axioms compact_weak_zero
#print axioms compact_zero

end ADM.Quantum.Osgood.Pair.Escape
