import TorusOrbitEnergyDyadic

/-! # Identification of the derivatives with the actual atlas Hessian -/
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


variable {d : ChartState}

theorem speed_mode (w : Window u a) (b : Gauge u) (hd : d ∈ domain s a)
    (j : Band) (k : Fin 2) :
    modalRead (b.speed d) j k = u.velocity d (basisBand j k) :=
  b.velocity (w.inside _ hd) _

theorem force_mode (w : Window u a) (b : Gauge u) (hd : d ∈ domain s a)
    (j : Band) (k : Fin 2) :
    modalRead (b.canonicalMomentum d) j k = u.force d (basisBand j k) := by
  rw [modalRead,pair_comm]
  exact b.force_pair (w.inside _ hd) _

theorem linear_speed (w : Window u a) (hd : d ∈ domain s a) (j : Band) (k : Fin 2) :
    HasDerivAt (fun t => u.velocity (ttRay t d) (basisBand j k))
      (oscillatorJet c d (0,0,basisBand j k)) 0 := by
  have he := w.inside _ (ttRay_mem (t:=0) (by norm_num) hd)
  rw [ttRay_center] at he
  rw [oscillator_momentum]
  cases j with
  | inl i =>
    by_cases hk : k = 0
    · simp only [basisBand,bandRead,if_pos hk]
      exact u.linear_velocity_shear he d.2.1 d.2.2 i
    simp only [basisBand,bandRead,if_neg hk,Atlas.velocity,show ((0,0,0):ChartState) = 0 from rfl,map_zero,mul_zero]
    simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  | inr i => exact u.linear_velocity_wave he d.2.1 d.2.2 i k

theorem linear_force (w : Window u a) (hd : d ∈ domain s a) (j : Band) (k : Fin 2) :
    HasDerivAt (fun t => u.force (ttRay t d) (basisBand j k))
      (-oscillatorJet c d (0,basisBand j k,0)) 0 := by
  have he := w.inside _ (ttRay_mem (t:=0) (by norm_num) hd)
  rw [ttRay_center] at he
  rw [oscillator_position]
  cases j with
  | inl i =>
    by_cases hk : k = 0
    · simp only [basisBand,lapWeight,if_pos hk,mul_zero,zero_mul,neg_zero]
      exact u.linear_force_shear he d.2.1 d.2.2 i
    simp only [basisBand,bandRead,if_neg hk,Atlas.force,show ((0,0,0):ChartState) = 0 from rfl,map_zero,mul_zero,neg_zero]
    simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  | inr i =>
    simp only [lapWeight,bandRead,siteFreq_eq i k]
    simpa only [neg_mul,mul_neg] using u.linear_force_wave he d.2.1 d.2.2 i k

theorem ttRay_near (hd : d ∈ domain s a) :
    ∀ᶠ t in 𝓝 (0:ℝ), ttRay t d ∈ domain s a := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht
  rw [Metric.mem_ball,dist_zero_right] at ht
  have hn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : ‖v‖ ≤ a) :
      ‖t • v‖ ≤ a := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.le).trans hv
  obtain ⟨h,⟨h₁,h₂⟩,h₃,h₄⟩ := domain_iff.mp hd
  exact domain_iff.mpr ⟨h,⟨hn h₁,hn h₂⟩,hn h₃,hn h₄⟩

#print axioms linear_speed
#print axioms linear_force
#print axioms ttRay_near
end ADM.Quantum.Osgood
