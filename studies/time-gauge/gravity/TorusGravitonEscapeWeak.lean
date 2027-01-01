import TorusGravitonEscapeSectors

/-! # Weak escape with an arbitrary overall phase, uniformly off the initial time -/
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

theorem project_distance (A : Set AllOcc) (x : ↥neutral) :
    ‖x-project A x‖^2 = ‖x‖^2 - ‖project A x‖^2 := by
  have he := project_inner A x (project A x)
  rw [project_idem] at he
  rw [norm_sub_sq (𝕜:=ℂ),← he,inner_self_eq_norm_sq]
  ring

theorem short (x : ↥neutral) (hε : 0 < ε) : ∃ N, ‖x - project (bounded N) x‖ < ε := by
  obtain ⟨F,hF⟩ := ((mass_sum x).eventually (lt_mem_nhds
    (sub_lt_self _ (sq_pos_of_pos hε)))).exists
  let N := F.sup Multiset.card
  have he : ∑ μ ∈ F, ‖x.val μ‖ ^ 2 ≤ ‖project (bounded N) x‖ ^ 2 := by
    have h := (mass_sum (project (bounded N) x)).summable.sum_le_tsum F
      (fun _ _ => sq_nonneg _)
    rw [(mass_sum _).tsum_eq] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun μ hμ => ?_)) h
    rw [project_apply,if_pos (show μ ∈ bounded N from (show μ.card ≤ F.sup Multiset.card from Finset.le_sup hμ))]
  refine ⟨N,?_⟩
  have hsq : ‖x-project (bounded N) x‖^2 < ε^2 := by
    rw [project_distance]
    linarith only [hF,he]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

theorem phase_unit (w : Window u a) (ρ : TorusQuantum.Width) (β : ScaleTT.Frame)
    (h t : ℝ) (hz : ‖z‖ = 1) : ‖z • state β ρ w h t‖ = 1 := by
  rw [norm_smul,hz,unit,one_mul]

theorem weak_bound (y x : ↥neutral) (N : ℕ) (hx : ‖x‖ = 1) :
    ‖⟪y,x⟫_ℂ‖ ≤ ‖y - project (bounded N) y‖ + ‖y‖ * ‖project (bounded N) x‖ := by
  have h := norm_inner_le_norm (𝕜:=ℂ) (y-project (bounded N) y) x
  rw [hx,mul_one,inner_sub_left,project_inner] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h (norm_inner_le_norm _ _))

theorem weak_zero (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (y : ↥neutral) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      ‖⟪y,z • state β ρ w h t⟫_ℂ‖ < ε := by
  obtain ⟨N,hN⟩ := short y (half_pos hε)
  have he : 0 < ε/2 / (‖y‖+1) := by positivity
  filter_upwards [finite_particles w ρ hm N hd he] with h hh t hδ ht z hz
  have hu := phase_unit w ρ β h t hz
  have hb := (lt_div_iff₀' (by positivity : 0 < ‖y‖+1)).mp (hh t hδ ht z hz)
  refine (weak_bound _ _ N hu).trans_lt ?_
  have hc := norm_nonneg (project (bounded N) (z • state β ρ w h t))
  linarith only [hN,hb,hc]

#print axioms project_distance
#print axioms short
#print axioms weak_bound
#print axioms weak_zero

end ADM.Quantum.Osgood.Pair.Escape
