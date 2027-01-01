import TorusGravitonEdgeEnergyInitial

/-! # Energy bound uniform in both unknown endpoints

The occupation bound is imposed on the physical input at x. The initial
vector used to parametrize the trajectory need not satisfy any such bound.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Occupation (ModeBound)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Real (exp)
open Noise
open Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N : ℕ} {y x₀ : ↥neutral}

open LatticeCharge (Site)

/-- Propagation from the specified input at x to any other t in the window.
The constant is independent of the occupation bound and of the frame unit. -/
theorem energy_from (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C ≥ (1:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ N : ℕ, ∀ x₀ : ↥neutral, ‖x₀‖ = 1 → ∀ x : ℝ, |x| ≤ a →
      (∀ i, ModeBound (clockU β ρ w x x₀).val i (N:ℝ)) →
      ∀ t : ℝ, |t| ≤ a →
        loadEnergy β ρ w x₀ t ≤ C * ((N:ℝ)+1) * β.unit ^ ((9:ℝ)/5) := by
  obtain ⟨G,hG,hg⟩ := energy_growth_from w ρ
  obtain ⟨D,_,hd⟩ := initial_bound w ρ
  let B := G * exp (4*a) * D
  refine ⟨max B 1,le_max_right _ _,?_⟩
  intro β hm N x₀ hu x hx hb t ht
  have hu' : ‖clockU β ρ w x x₀‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map,hu]
  have h := hd β hm N (Nat.cast_nonneg N) _ hu' hb
  have hp := β.positive
  calc
    _ ≤ G * loadEnergy β ρ w x₀ x := hg _ hm _ hu.le x hx t ht
    _ ≤ G * (exp (4*a) * loadEnergy β ρ w (clockU β ρ w x x₀) 0) :=
      mul_le_mul_of_nonneg_left (launch_compare w ρ β x₀ hx) hG.le
    _ ≤ G * (exp (4*a) * (D * ((N:ℝ)+1) * β.unit ^ ((9:ℝ)/5))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) hG.le
    _ = B * ((N:ℝ)+1) * β.unit ^ ((9:ℝ)/5) := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

/-- Launch exactly the same input y at any unknown x by changing only
the vector at the reference scale used to parametrize the solution. -/
theorem energy_bound (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C ≥ (1:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ N : ℕ,
      ∀ y : ↥neutral, ‖y‖ = 1 → (∀ i, ModeBound y.val i (N:ℝ)) →
        ∀ x, |x| ≤ a → ∀ t, |t| ≤ a →
          loadEnergy β ρ w ((clockU β ρ w x).symm y) t ≤
            C * ((N:ℝ)+1) * β.unit ^ ((9:ℝ)/5) := by
  obtain ⟨C,hC,h⟩ := energy_from w ρ
  refine ⟨C,hC,?_⟩
  intro β hm N y hy hb x hx
  refine h β hm N _ ?_ x hx ?_
  · rwa [LinearIsometryEquiv.norm_map]
  · rwa [LinearIsometryEquiv.apply_symm_apply]

/-- In particular the number of prepared sites does not enter this bound. -/
theorem prepared_energy (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C ≥ (1:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ {S : Finset Site} {z : Site → ℂ} {N : ℕ} {y : ↥neutral}, Prepared S z N y →
        ∀ x, |x| ≤ a → ∀ t, |t| ≤ a →
          loadEnergy β ρ w ((clockU β ρ w x).symm y) t ≤
            C * ((N:ℝ)+1) * β.unit ^ ((9:ℝ)/5) := by
  obtain ⟨C,hC,h⟩ := energy_bound w ρ
  exact ⟨C,hC,fun β hm _ _ _ _ hp => h β hm _ _ hp.unit hp.bound⟩

#print axioms energy_from
#print axioms energy_bound
#print axioms prepared_energy

end ADM.Quantum.Osgood.Pair.Edge
