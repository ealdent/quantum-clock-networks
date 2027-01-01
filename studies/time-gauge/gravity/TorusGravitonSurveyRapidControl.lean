import TorusGravitonSurveyWave
import TorusGravitonEdgeTravel
import TorusGravitonRun

/-! # Pair control for arbitrary launch and a uniform bound on mode means -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey

open Filter
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusAtlas.Clip.Boundary (particles)
open AntiWick.Infinite (neutral vacuum vacuum_unit)
open AntiWick.Infinite.Occupation (ModeBound)
open Sample (Hilbert)
open Edge (travel travel_self travel_unit)
open Real (exp)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h C D r : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N n : ℕ} {i : Site}
  {y : Hilbert} {ψ : ℝ → Hilbert}

/-- A single disk strictly inside the unit disk works for the full lattice,
both signs of the branch, and every choice of the two offsets in the window. -/
theorem site_radius (s a : ℝ) (hc : c ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ i : Site, ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → ‖disk (gain s c i) x t‖ ≤ r := by
  obtain ⟨r,hr,hr',h⟩ := disk_radius (abs_pos.mpr (scale_ne s hc)) a
  refine ⟨r,hr,hr',fun i x t hx ht => h _ x t ?_ hx ht⟩
  change |scale s c| ≤ |scale s c * siteFreq i|
  rw [abs_mul,abs_of_pos (siteFreq_pos i)]
  exact le_mul_of_one_le_right (abs_nonneg _) (TensorForm.K_ge_one _)

/-- A finite particle input has a simultaneous bound on all the mode means. -/
theorem finite_mode_cap (hy : y ∈ particles) :
    ∃ N : ℕ, ∀ j, ModeBound y.val j (N:ℝ) := by
  obtain ⟨B,_,hB⟩ := finite_totalBound hy
  obtain ⟨N,hN⟩ := exists_nat_ge B
  exact ⟨N,fun j S => (hB.mode j S).trans hN⟩

/-- No finite support requirement on the time-evolved state or the input.
The coefficient here is uniform in all input states satisfying the cap. -/
theorem control_capped (w : Window u a) (ρ : TorusQuantum.Width) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ h : ℝ, 0 < h → h ≤ ((allowance s)⁻¹)^2 →
      ∀ y : Hilbert, ‖y‖ = 1 → (∀ j, ModeBound y.val j (N:ℝ)) →
      ∀ x : ℝ, |x| ≤ a → Controlled s c a C h (travel β ρ w h x y) := by
  obtain ⟨F,hF,hf⟩ := control_energy w ρ
  obtain ⟨G,hG,hg⟩ := Edge.energy_bound w ρ
  have hG₀ := zero_le_one.trans hG
  refine ⟨F * (G * ((N:ℝ)+1) + 2),by positivity,?_⟩
  intro β hm h hh hs y hy hb x hx
  let b := atPlanck β h
  have hq : b.hbar ^ ((9:ℝ)/10) = b.unit ^ ((9:ℝ)/5) := by
    rw [ScaleTT.Frame.hbar,← Real.rpow_natCast_mul b.positive.le]
    norm_num
  have hv : ‖(clockU b ρ w x).symm y‖ = 1 := by rw [LinearIsometryEquiv.norm_map,hy]
  refine hf (G * ((N:ℝ)+1)) (by positivity) _ hv β hm h hh hs ?_
  intro t ht
  rw [hq]
  exact hg b (at_matched hm h) N y hy hb x hx t ht

/-- Inside the finite table the nonlinear error is exponentially small in n. -/
theorem control_entries (hC : 0 ≤ C) (hh : 0 < h)
    (hf : Controlled s c a C h ψ) (hn : Budget h n)
    (hi : siteFreq i ≤ 4 * (n:ℝ)^5) :
    ∀ j l : ℕ, j < n+1 → l < n+1 → ∀ b : ℝ, |b| ≤ a →
      ∃ z : ℂ, HasDerivAt (fun r => unitEntry i (ψ r).val j l) z b ∧
        ‖z - rhs (gain s c i) b (unitEntry i (ψ b).val) j l‖ ≤
          C * ((n:ℝ)+1)^2 * (1/2:ℝ)^n := by
  intro j l hj hl b hb
  obtain ⟨z,hz,hb'⟩ := hf i (n+1) j l hj hl b hb
  refine ⟨z,hz,hb'.trans ?_⟩
  rw [Nat.cast_add,Nat.cast_one,mul_right_comm C,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hn) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [hi])) (Real.rpow_nonneg hh.le _)

#print axioms site_radius
#print axioms finite_mode_cap
#print axioms control_capped
#print axioms control_entries

end ADM.Quantum.Osgood.Pair.Survey
