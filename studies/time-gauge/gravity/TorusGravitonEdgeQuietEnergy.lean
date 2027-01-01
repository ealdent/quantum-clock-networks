import TorusGravitonEdgeBudget
import TorusOccupationControl

/-! # Uniform energy suppression for growing neutral inputs -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open AntiWick.Infinite.Occupation (ModeBound)
open Sample (Hilbert)

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h C M ε η δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N : ℕ}
  {y : Hilbert} {f : Labels → ℝ} {U : Set Labels}

theorem Affordable.power (hb : Affordable h N) (hh : 0 < h) :
    ((N:ℝ)+1) * h ^ ((1:ℝ)/128) ≤ 1 := by
  apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : (8:ℕ) ≠ 0)).mp
  rw [mul_pow,one_pow,← Real.rpow_mul_natCast hh.le,
    show (1:ℝ)/128 * ((8:ℕ):ℝ) = 1/16 by norm_num]
  exact hb

theorem Affordable.price (hb : Affordable h N) (hh : 0 < h) :
    ((N:ℝ)+1) * (Real.sqrt h) ^ ((9:ℝ)/5) ≤ h ^ ((571:ℝ)/640) := by
  have he : (Real.sqrt h) ^ ((9:ℝ)/5) = h ^ ((1:ℝ)/128) * h ^ ((571:ℝ)/640) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hh.le,← Real.rpow_add hh]
    norm_num
  rw [he,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (hb.power hh)

theorem quiet_limit (C : ℝ) :
    Tendsto (fun h : ℝ => C * h ^ ((571:ℝ)/640)) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [Real.zero_rpow (by norm_num : (571:ℝ)/640 ≠ 0),mul_zero] using
    (hh.rpow_const (Or.inr (by norm_num : 0 ≤ (571:ℝ)/640))).const_mul C

/-- The initial cap enters linearly, hence the phase preparation can grow
with resolution and the expected clipped energy still tends to zero. -/
theorem quiet_energy (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C ≥ (1:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ h : ℝ, 0 < h → ∀ N : ℕ, Affordable h N →
      ∀ y : Hilbert, ‖y‖ = 1 → (∀ j, ModeBound y.val j (N:ℝ)) →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        (Noise.meter (atPlanck β h) ρ w t).expect (travel β ρ w h x y t).val ≤
          C * h ^ ((571:ℝ)/640) := by
  obtain ⟨C,hC,h⟩ := energy_bound w ρ
  refine ⟨C,hC,?_⟩
  intro β hm d hd N hb y hy hmodes x t hx ht
  have he := h (atPlanck β d) (at_matched hm d) N y hy hmodes x hx t ht
  have hu : (atPlanck β d).unit = Real.sqrt d := by rw [atPlanck_pos β hd]; rfl
  rw [hu,mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hb.price hd) (zero_le_one.trans hC))

/-- The compact orbit minimum at the matched widths is below the actual
energy symbol in the correctly scaled Husimi variables. -/
theorem quiet_floor {F : ℝ → Detector}
    (hF : OrbitMinimum a (costAt (unitFrame (Pair.frame s)) ρ w vacuumEnergy) F)
    (hm : Matched s β) (hh : 0 < h) (ht : |t| ≤ a) (z : Labels) :
    (F t).value (Real.sqrt h • z) ≤ (Noise.meter (atPlanck β h) ρ w t).value z := by
  have hw : (atPlanck β h).width = (Pair.frame s).width :=
    (atPlanck_width β h).trans (funext hm)
  have he := hF.lower t ht (Real.sqrt h • z) 0
  rw [shiftLabel_zero,costAt,rawState] at he
  rw [Noise.meter_value,Noise.energy,Noise.phasePoint,unit_data hw ρ w.pos,
    show (atPlanck β h).unit = Real.sqrt h by rw [atPlanck_pos β hh]; rfl]
  exact he

/-- At the origin the whole translation orbit consists of a single point.
A low enough energy forces every fixed finite block of raw scaled labels
into its prescribed neighborhood, with one threshold for the whole window. -/
theorem quiet_separation (w : Window u a) (ρ : TorusQuantum.Width)
    (hU : U ∈ 𝓝 (0 : Labels)) :
    ∃ δ > (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ h : ℝ, 0 < h → ∀ t : ℝ, |t| ≤ a → ∀ z : Labels,
        (Noise.meter (atPlanck β h) ρ w t).value z < δ → Real.sqrt h • z ∈ U := by
  obtain ⟨_,_,_,_,F,hF,_,q⟩ := vacuum_barrier (unitFrame (Pair.frame s)) ρ w w.pos.le le_rfl
  obtain ⟨S,r,hr,hsub⟩ := AntiWick.Infinite.Occupation.box_inside hU
  have hr' : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j ∈ S, d < r j :=
    (eventually_all_finset S).mpr (fun j _ => (gt_mem_nhds (hr j) :
      {d | d < r j} ∈ 𝓝 (0:ℝ)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨d,hd,hd'⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and hr').exists
  obtain ⟨δ,hδ,hs⟩ := q.separates S d hd
  refine ⟨δ,hδ,?_⟩
  intro β hm h hh t ht z hz
  obtain ⟨θ,hθ⟩ := hs t ht _ ((quiet_floor hF hm hh ht z).trans_lt hz)
  refine hsub _ (fun j hj => lt_trans ?_ (hd' j hj))
  simpa only [Pi.zero_apply,dist_zero_left,shiftLabel,AntiWick.turn,norm_mul,
    Bargmann.phase_norm,one_mul] using hθ j hj

#print axioms Affordable.price
#print axioms quiet_limit
#print axioms quiet_energy
#print axioms quiet_floor
#print axioms quiet_separation

end ADM.Quantum.Osgood.Pair.Edge
