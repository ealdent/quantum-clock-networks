import TorusOrbitEnergyModes

/-! # The Einstein rate remainder in all Fourier seminorms -/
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
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


/-- The nonlinear remainder is superlinear in the physical L² norm and rapid
in all frequencies. This is uniform over the entire closed clipping window. -/
theorem rapid_remainder (w : Window u a) (n : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ j : Band,
      magBand (vacuumRemainder u d) j ≤
        B * sizeTT d ^ ((5:ℝ)/4) / bandFreq j ^ (2*n) := by
  obtain ⟨b⟩ := TorusAtlas.gauge_exists u
  obtain ⟨V,hV,hv⟩ := modal_remainder (A:=b.speed) (speed_taylor w b) n
  obtain ⟨F,hF,hf⟩ := modal_remainder (A:=b.canonicalMomentum) (force_taylor w b) n
  refine ⟨2*(V+F),by positivity,fun d hd j => ?_⟩
  have h₀ := ttRay_mem (t:=0) (by norm_num) hd
  have h₁ := w.inside _ h₀
  rw [ttRay_center] at h₁
  have velocity (k : Fin 2) :
      |vacuumRemainder u d (0,0,basisBand j k)| ≤
        V * radiusTT d ^ 10 / bandFreq j ^ (2*n) := by
    have h := hv d hd j k _ ((linear_speed w hd j k).congr_of_eventuallyEq
      ((ttRay_near hd).mono fun t ht => speed_mode w b ht j k)) (by
        rw [speed_mode w b h₀,ttRay_center,u.origin_velocity h₁])
    rw [speed_mode w b hd] at h
    exact h
  have force (k : Fin 2) :
      |vacuumRemainder u d (0,basisBand j k,0)| ≤
        F * radiusTT d ^ 10 / bandFreq j ^ (2*n) := by
    have h := hf d hd j k _ ((linear_force w hd j k).congr_of_eventuallyEq
      ((ttRay_near hd).mono fun t ht => force_mode w b ht j k)) (by
        rw [force_mode w b h₀,ttRay_center,u.origin_force h₁])
    rw [force_mode w b hd] at h
    rw [vacuumRemainder,ContinuousLinearMap.sub_apply,clockJet,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [Atlas.force,neg_mul,neg_sub_neg,abs_sub_comm] at h
    exact h
  rw [magBand,posBand,momBand,← radiusTT_ten]
  exact (add_le_add (add_le_add (force 0) (force 1))
    (add_le_add (velocity 0) (velocity 1))).trans_eq (by ring)

theorem actual_remainder (w : Window u a) : ∃ B ≥ 0, RateRemainder u a B := by
  obtain ⟨B,hB,h⟩ := rapid_remainder w 3
  obtain ⟨C,hC,hc⟩ := radiusTT_bounded s a
  refine ⟨B * C^2,by positivity,fun d hd j => (h d hd j).trans ?_⟩
  rw [← radiusTT_ten,show 10 = 2+8 from rfl,pow_add,radiusTT_pow]
  rw [← mul_assoc B]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radiusTT_nonneg _) (hc d hd) 2) hB)
      (sizeTT_nonneg d)) (pow_nonneg (bandFreq_pos j).le _)

#print axioms rapid_remainder
#print axioms actual_remainder
end ADM.Quantum.Osgood
