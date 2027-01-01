import TorusOrbitEnergyStaticLine

/-! # The full nonlinear rate remainder at a homogeneous anisotropic metric -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}
open LatticeChart (scalarEq vectorEq)
open LatticeLift (kin flux pair_rate flux_left flux_scale_right)
open TorusMetric (normal bend drift)

theorem static_remainder (M : Margin u a e) (S : StaticScaling u a e) (n : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ j : Band,
      magBand (staticError u e d) j ≤
        B * sizeTT (perturb e d) ^ ((5:ℝ)/4) / bandFreq j ^ (2*n) := by
  obtain ⟨b⟩ := TorusAtlas.gauge_exists u
  obtain ⟨V,hV,hv⟩ := modal_remainder (A:=fun d => b.speed (offset e d))
    (offset_speed M b) n
  obtain ⟨F,hF,hf⟩ := modal_remainder (A:=fun d => b.canonicalMomentum (offset e d))
    (offset_force M b) n
  refine ⟨2*(V+F),by positivity,fun d hd j => ?_⟩
  have hR := M.retreat_mem hd
  have h₀ := M.offset_mem (ttRay_mem (t:=0) (by norm_num) hR)
  have h₁ := S.stationary _ (domain_iff.mp hd).1
  have velocity (k : Fin 2) :
      |staticError u e d (0,0,basisBand j k)| ≤
        V * radiusTT (retreat e d) ^ 10 / bandFreq j ^ (2*n) := by
    have h := hv _ hR j k _ ((static_speed_linear M hd _).congr_of_eventuallyEq
      ((ttRay_near hR).mono fun t ht => speed_mode M.wide b (M.offset_mem ht) j k)) (by
        rw [speed_mode M.wide b h₀,offset_zero,Atlas.velocity]
        change (-4/c) * fderiv ℝ u.H (staticState d.1 e) _ = 0
        rw [h₁,ContinuousLinearMap.zero_apply,mul_zero])
    rw [speed_mode M.wide b (M.offset_mem hR),offset_retreat] at h
    exact h
  have force (k : Fin 2) :
      |staticError u e d (0,basisBand j k,0)| ≤
        F * radiusTT (retreat e d) ^ 10 / bandFreq j ^ (2*n) := by
    have h := hf _ hR j k _ ((static_force_linear M hd _).congr_of_eventuallyEq
      ((ttRay_near hR).mono fun t ht => force_mode M.wide b (M.offset_mem ht) j k)) (by
        rw [force_mode M.wide b h₀,offset_zero,Atlas.force]
        change -(-4/c) * fderiv ℝ u.H (staticState d.1 e) _ = 0
        rw [h₁,ContinuousLinearMap.zero_apply,mul_zero])
    rw [force_mode M.wide b (M.offset_mem hR),offset_retreat,
      Atlas.force,neg_mul,neg_mul,neg_sub_neg,abs_sub_comm] at h
    exact h
  rw [magBand,posBand,momBand]
  refine (add_le_add (add_le_add (force 0) (force 1))
    (add_le_add (velocity 0) (velocity 1))).trans ?_
  calc
    _ = 2*(V+F) * radiusTT (retreat e d) ^ 10 / bandFreq j ^ (2*n) := by ring
    _ ≤ _ := by
      rw [radiusTT_ten,retreat_size]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg (by norm_num) (sizeTT_nonneg _))
          (mul_le_of_le_one_left (sizeTT_nonneg _) (by norm_num)) (by norm_num))
        (by positivity)) (pow_nonneg (bandFreq_pos _).le _)

#print axioms static_remainder
end ADM.Quantum.Osgood
