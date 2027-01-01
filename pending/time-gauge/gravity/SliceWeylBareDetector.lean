import SliceWeylBareUniform

/-! # A single occupation projection for the entire family of carrier choices -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bare
open Set Filter ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.LatticeCharge (Site)
open ADM.Quantum.Osgood (siteFreq siteFreq_pos clockU atPlanck)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.Osgood.Pair.Sample (Hilbert)
open ADM.Quantum.Osgood.Pair.Escape (few bounded project project_le project_apply
  project_inner project_idem project_mono mass_sum source source_mass sparse_test)
open ADM.Quantum.AntiWick.Infinite (AllMode AllOcc)
open ADM.Quantum.AntiWick.Infinite.Occupation (ParticleCap ModeBound TotalBound)
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
variable {x y : Hilbert} {s c a h t δ ε B M b r : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {n N L R : ℕ} {i : Site} {S : Finset Site}

open ADM.Slice.WaveSharp
variable {ξ η : Space} {p : Lift.Scheme}

/-- Many distinct modes are occupied with high probability. The bound on the
initial expected number is global and entails no condition on wave numbers. -/
theorem many (w : Window u a) (ρ : TorusQuantum.Width) (B : ℝ)
    (hB : 0 ≤ B) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x : Hilbert, ‖x‖ = 1 → TotalBound x.val B →
      ∀ N : ℕ, N ≤ (level h)^14 → ‖project (few N) (run β ρ w x h t)‖ < ε := by
  let b := min (Escape.floor a δ) 1
  have hb : 0 < b := lt_min (Escape.floor_pos a hd) zero_lt_one
  obtain ⟨m,hm⟩ := exists_nat_gt ((8*B+7)/(b*ε)^2)
  filter_upwards [count w ρ hd,level_limit.eventually (eventually_ge_atTop m)]
    with h hc hn β hβ t ht ha x hx hi N hN
  have hl := (div_lt_iff₀ (by positivity : 0 < (b*ε)^2)).mp
    (hm.trans_le (Nat.cast_le (α:=ℝ) |>.mpr hn))
  have hm' : 0 < m := by exact_mod_cast lt_trans (by positivity : 0 < (8*B+7)/(b*ε)^2) hm
  have h₁ : (1:ℝ) ≤ level h := by exact_mod_cast le_trans hm' hn
  have h₂ : 1 ≤ (level h:ℝ)^14 := one_le_pow₀ h₁
  have h₃ : (N:ℝ) ≤ (level h:ℝ)^14 := by exact_mod_cast hN
  have h₄ : 8*B + 2*(N:ℝ) + 5 ≤ (8*B+7)*(level h:ℝ)^14 := by
    linarith only [h₂,h₃, mul_le_mul_of_nonneg_left h₂ hB]
  have h₅ : 0 < (level h:ℝ) := zero_lt_one.trans_le h₁
  apply (mul_lt_mul_iff_right₀ hb).mp
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos hb he).le
  apply (mul_lt_mul_iff_right₀ (pow_pos h₅ 15)).mp
  refine ((hc β hβ t ht ha x hx B hi N).trans h₄).trans_lt ?_
  exact (mul_lt_mul_of_pos_right hl (pow_pos h₅ 14)).trans_eq (by ring)

theorem project_cap (hx : ParticleCap x.val N) (h : N ≤ L) : project (few L) x = x := by
  refine Subtype.ext (lp.ext (funext fun μ => ?_))
  rw [project_apply]
  by_cases hv : x.val μ = 0
  · simp [hv]
  exact if_pos (Escape.bounded_subset L ((hx μ hv).trans h))

/-- One binary measurement suffices. For each desired confidence it may be
held fixed in h. The schedule N = level h is also covered eventually. -/
theorem detector (w : Window u a) (ρ : TorusQuantum.Width)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ᶠ h : ℝ in 𝓝[>] 0, N₀ ≤ level h ∧
      ∀ N : ℕ, N₀ ≤ N → N ≤ (level h)^14 →
      ∀ R S : ℕ, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      ‖project (few N) (run β ρ w (six.physical R ξ) h t)‖^2 < ε ∧
      ∀ (ω : Occ → ℝ) (τ : ℝ), 1-ε < ‖project (few N) (six.physical S (Lift.move ω τ η))‖^2 := by
  obtain ⟨ξ',hu,hx,I,hI⟩ := below_near hξ (half_pos he)
  obtain ⟨η',hv,hy,L,hL⟩ := below_near hη (half_pos he)
  refine ⟨L+6,?_⟩
  filter_upwards [many w ρ ((I+6:ℕ):ℝ) (by positivity) hd (half_pos he),
    level_limit.eventually (eventually_ge_atTop (L+6))] with h hc hl
  refine ⟨hl,?_⟩
  intro N hN hn R S β hm t ht ha
  constructor
  · let x := run β ρ w (six.physical R ξ) h t
    let x' := run β ρ w (six.physical R ξ') h t
    have hu' := ((six.physical R).norm_map ξ').trans hu
    have hp : ‖project (few N) x'‖ < ε/2 :=
      hc β hm t ht ha _ hu' ((physical_cap six R hI).total hu') N hn
    have hu₀ : ‖x‖ = 1 := by unfold x; rw [run_norm,LinearIsometry.norm_map,hξ]
    have hdiff : ‖project (few N) x - project (few N) x'‖ < ε/2 := by
      rw [← map_sub]
      exact (project_le _ _).trans_lt (by
        unfold x x'
        rw [run_diff,← map_sub,LinearIsometry.norm_map]
        exact hx)
    have hle := (project_le (few N) x).trans_eq hu₀
    exact (show ‖project (few N) x‖^2 ≤ ‖project (few N) x‖ by
        linarith only [mul_nonneg (norm_nonneg (project (few N) x)) (sub_nonneg.mpr hle)]).trans_lt
      ((norm_le_norm_sub_add _ _).trans_lt ((add_lt_add hdiff hp).trans_eq (add_halves ε)))
  · intro ω τ
    let y := six.physical S (Lift.move ω τ η)
    let y' := six.physical S (Lift.move ω τ η')
    have hfix : project (few N) y' = y' := project_cap (flow_cap six S hL ω τ) hN
    have hy' : ‖project (few N) y'‖ = 1 := by
      rw [hfix]
      unfold y'
      rw [LinearIsometry.norm_map,Lift.move_norm,hv]
    have hdiff : ‖project (few N) y' - project (few N) y‖ < ε/2 := by
      rw [norm_sub_rev,← map_sub]
      exact (project_le _ _).trans_lt (by
        unfold y y'
        rw [← map_sub,LinearIsometry.norm_map,← map_sub,Lift.move_norm]
        exact hy)
    have h₁ := (norm_le_norm_sub_add (project (few N) y') (project (few N) y))
    rw [hy'] at h₁
    change 1-ε < ‖project (few N) y‖^2
    linarith only [hdiff,h₁,sq_nonneg (‖project (few N) y‖-1)]

#print axioms many
#print axioms project_cap
#print axioms detector
end ADM.Slice.Tidal.Fock.Bare
