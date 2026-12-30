import TorusResponseGauge

/-! # Leading agreement of the enlarged Hamilton equations with the ADM shear force -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Response
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open LatticeShear (Probe shear shear_probe bending unit_norm unit_planar)
open LatticeChart (unitCoord)
open LatticeLift

variable {S : Finset Site} {s c r : ℝ}

open LatticeShear (force)

variable (u : Chart S s c)

/-- The lapse and shift need not be regular in wave amplitude. A matching
tangent may have arbitrary homogeneous and oscillatory components.
The other allowed choice is the unperturbed lapse with any shift. -/
theorem adm_pressure (h : Inside s u.t ((0,0,0) : Input S)) (i : ↥S) (b : Fin 2)
    (N : ℝ → R) (X : ℝ → Vec R)
    (hm : ∀ᶠ a in 𝓝[≠] (0:ℝ),
      Matches u (start 0 i b a) (N a) (X a) ∨ N a = (-4/c : ℝ) • (1:R)) :
    Tendsto (fun a => force c (N a) (X a) (shear i.val.1.val) (u.P (start 0 i b a))
      (u.sym _) / a^2) (𝓝[≠] 0) (𝓝 (8/c)) := by
  obtain ⟨v⟩ := LatticeChart.chart_exists S 0 u.branch
  rw [show 8/c = -2 * (-4/c) by ring]
  refine (LatticeShear.force_limit v i b N X (lapse_limit u h i b N X hm)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((start_tendsto 0 i b).eventually h.nhds),
    mem_nhdsWithin_of_mem_nhds (LatticeShear.small_ray v (unitCoord i b))] with a hu hv
  have e : u.P (start 0 i b a) = v.P (0,0,a • unitCoord i b) :=
    u.P_embed v (d := (0,0,a • unitCoord i b)) hu hv
  unfold LatticeShear.response
  congr 2
  exact e.symm

/-- The same initial shifted-momentum reading is used on the actual canonical
trajectory and in the ADM force. The discrepancy divided by amplitude squared
vanishes. This is an initial-response statement only. -/
theorem initial_agreement (h : Inside s u.t ((0,0,0) : Input S)) (i : ↥S) (b : Fin 2)
    {ε : ℝ} {γ : ℝ → ℝ → Input S}
    (he : ∀ᶠ a in 𝓝 0, Evolution u (start 0 i b a) ε (γ a))
    (N : ℝ → R) (X : ℝ → Vec R)
    (hm : ∀ᶠ a in 𝓝[≠] (0:ℝ),
      Matches u (start 0 i b a) (N a) (X a) ∨ N a = (-4/c : ℝ) • (1:R)) :
    Tendsto (fun a =>
      (deriv (fun t => shearReading u (shear i.val.1.val) (γ a t)) 0 -
        force c (N a) (X a) (shear i.val.1.val) (u.P (γ a 0)) (u.sym _)) / a^2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hp := (trajectory_pressure u h i b he).sub (adm_pressure u h i b N X hm)
  rw [mul_zero,neg_zero,Real.exp_zero,mul_one,sub_self] at hp
  refine hp.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds he] with a ha
  rw [← sub_div,ha.initial]

#print axioms adm_pressure
#print axioms initial_agreement
/-- A constant TT test is invariant under every finite spatial translation. -/
theorem mean_translated {θ : Tensor R} (hθ : Probe θ) (z : Point) (A : Tensor R) :
    avg (pair θ (LatticeChart.shifted z A)) = avg (pair θ A) := by
  have h : LatticeChart.shifted z θ = θ := by
    rw [← uniform_project hθ]
    funext i j
    rw [LatticeChart.shifted,uniform,translate_smul]
    rfl
  simpa only [h] using LatticeChart.avg_pair_shift z θ A

/-- Even after any translation, the shifted momentum alone separates the
developed datum from every wave-only chart on this branch. -/
theorem departure_mod_translations (h : Inside s u.t ((r,0,0) : Input S))
    (i : ↥S) (b : Fin 2) :
    ∀ᶠ a in 𝓝[≠] (0:ℝ), ∀ (ε : ℝ) (γ : ℝ → Input S),
      Evolution u (start r i b a) ε γ →
      ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ (T : Finset Site) (s' : ℝ)
        (v : LatticeChart.Chart T s' c) (y : LatticeChart.Input T) (z : Point),
        u.P (γ t) ≠ LatticeChart.shifted z (v.P y) := by
  have hθ := shear_probe (TensorForm.forward_ne i.val.1.property)
  filter_upwards [immediate_departure u h i b] with a ha ε γ hγ
  filter_upwards [ha ε γ hγ] with t ht T s' v y z he
  have hw : (u.W (γ t)).P =
      c • (volumeCovector (u.z (γ t)) 1).1 + u.P (γ t) := rfl
  have hz : shearReading u (shear i.val.1.val) (γ t) = 0 := by
    rw [shearReading,hw,add_sub_cancel_left,he,mean_translated hθ,LatticeChart.Chart.P,
      pair_add,pair_rate,map_add,map_smul,hθ.field_zero,
      (v.complement y).cut _ hθ.sym hθ.trace hθ.tt.div,smul_zero,add_zero]
  have hp := ht.2.1
  rw [hz,zero_div,mul_zero] at hp
  exact lt_irrefl _ hp

#print axioms departure_mod_translations

end ADM.Quantum.TorusModuli.Response
