import SliceWeylBareSeat

/-! # Moving reserve codes, with a common threshold in the physical Planck parameter -/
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

private theorem perturb {x' y' : Hilbert} {z : ℂ} (hz : ‖z‖ = 1)
    (hx : ‖x - x'‖ < ε/4) (hy : ‖y - y'‖ < ε/4)
    (hxy : |‖x' - z • y'‖ - Real.sqrt 2| < ε/2) :
    |‖x - z • y‖ - Real.sqrt 2| < ε := by
  have h : |‖x-z • y‖ - ‖x'-z • y'‖| < ε/2 := by
    refine (abs_norm_sub_norm_le _ _).trans_lt ?_
    rw [show x-z • y-(x'-z • y') = x-x'-z • (y-y') by rw [smul_sub]; abel]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul,hz,one_mul]
    linarith only [hx,hy]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h hxy).trans_eq (add_halves ε))

/-- The same threshold works for any two admissible coding schemes, with no
restriction on carrier frequencies. Only the number of added particles enters. -/
theorem seats (w : Window u a) (ρ : TorusQuantum.Width)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∃ k > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      ∀ (p q : Lift.Scheme) (J : Lift.Reserve p) (K : Lift.Reserve q) (R S : ℕ),
      (p.extra R:ℝ) ≤ k * Real.log (1/h)^3 → (q.extra S:ℝ) ≤ k * Real.log (1/h)^3 →
      ∀ (ω : Occ → ℝ) (τ : ℝ) (z : ℂ), ‖z‖ = 1 →
        |‖run β ρ w (J.physical R ξ) h t -
          z • K.physical S (Lift.move ω τ η)‖ - Real.sqrt 2| < ε := by
  obtain ⟨ξ',hu,hx,N,hN⟩ := below_near hξ (show 0 < ε/4 by positivity)
  obtain ⟨η',hv,hy,L,hL⟩ := below_near hη (show 0 < ε/4 by positivity)
  obtain ⟨k,hk,hg⟩ := growing_distance w ρ hd (half_pos he)
  refine ⟨k/2,half_pos hk,?_⟩
  filter_upwards [hg,volume_limit.eventually (eventually_ge_atTop (((N:ℝ)+L)/(k/2)))]
    with h hprice hl β hm t ht ha p q J K R S hR hS ω τ z hz
  have hlarge := (div_le_iff₀' (half_pos hk)).mp hl
  have hu' := ((J.physical R).norm_map ξ').trans hu
  have hv' := ((K.physical S).norm_map (Lift.move ω τ η')).trans ((Lift.move_norm ω τ η').trans hv)
  have hb : TotalBound (J.physical R ξ').val (k * Real.log (1/h)^3) := by
    intro F
    refine ((physical_cap J R hN).total hu' F).trans ?_
    rw [Nat.cast_add]
    linarith only [hlarge,hR,Nat.cast_nonneg (α:=ℝ) L]
  have hb' : TotalBound (K.physical S (Lift.move ω τ η')).val (k * Real.log (1/h)^3) := by
    intro F
    refine ((flow_cap K S hL ω τ).total hv' F).trans ?_
    rw [Nat.cast_add]
    linarith only [hlarge,hS,Nat.cast_nonneg (α:=ℝ) N]
  refine perturb hz ?_ ?_ (hprice β hm t ht ha _ _ hu' hv' hb hb' z hz)
  · rw [run_diff,← map_sub,LinearIsometry.norm_map]
    exact hx
  · rw [← map_sub,LinearIsometry.norm_map,← map_sub,Lift.move_norm]
    exact hy

#print axioms seats
end ADM.Slice.Tidal.Fock.Bare
