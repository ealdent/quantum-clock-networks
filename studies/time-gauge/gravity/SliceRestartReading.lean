import SliceRestartTransport

/-! # Joint small-time, small-h localization after any sufficiently recent restart -/
noncomputable section
namespace ADM.Slice.Restart
open Quantum Filter Set
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (turn Invariant)
open AntiWick.Infinite (neutral AllMode End embed vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized vacuum_localized)
open LatticeCharge (Site)
open TorusQuantum (Mode)
open Motion (Launch WaveBounds label)
open Motion.Readout (meter speed speed_pos)
open Osgood (Detector Probe BddTwo expect expect_centered expect_le atPlanck atPlanck_pos
  atPlanck_width atPlanck_limit unitFrame classicalRate fullBracket classicalRate_bound
  fullBracket_joint physical_bracket shearDetector_lifts shearProbe_smooth shearX)
open Sharp.Free (path)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a T p ε η δ h r t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {j : Fin 5} {γ : ℝ → TorusAtlas.State} {α : Labels} {ψ : ℝ → ↥neutral}

def state (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : ℝ → ↥neutral) (h r t : ℝ) :=
  (path β ρ w h).U h⁻¹ r t (ψ h)

theorem state_norm (hp : Localized α ψ) (hh : 0 < h) :
    ‖state β ρ w ψ h r t‖ = 1 := by rw [state,TorusUnitary.Path.U_norm,hp.unit h hh]

variable {S : Finset Site} {B : Detector} {H : Probe (Mode S)}

theorem cylinder_drift (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hp : Localized α ψ) (hg : BddTwo H) (hl : B.Lifts (embed S) H)
    (hz : B.value α = 0) (hη : 0 < η) :
    Near (fun h r t => expect (B.dilate (Real.sqrt h)).act (state β ρ w ψ h r t) < η) := by
  obtain ⟨M,hM,hb⟩ := rate_upper β ρ w hg hl
  let D := η / (4*M)
  have hd : 0 < D := by unfold D; positivity
  have hi : Tendsto (fun h => ‖(B.dilate (Real.sqrt h)).act (ψ h)‖)
      (𝓝[>] 0) (𝓝 0) := by
    have h := hp.limit B.value B.measurable B.bounded B.invariant
      (hl.continuous hg).continuousAt
    rw [hz] at h
    simpa only [Complex.ofReal_zero,zero_smul,sub_zero] using h
  refine ⟨D,hd,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hi.eventually (gt_mem_nhds (half_pos hη))]
    with h hh hs r t hr ht
  let Y := (B.dilate (Real.sqrt h)).act
  have he := expect_le (hp.unit h hh.1).le
    (atSlice_drift (path β ρ w h) h Y (hb h hh.1 hh.2) r t)
  rw [expect_atSlice] at he
  have he' := expect_centered Y (hp.unit h hh.1) 0
  rw [Complex.ofReal_zero,zero_smul,sub_zero,sub_zero] at he'
  have hv : M * |t-r| ≤ η/2 := by
    have ha := (abs_sub t r).trans (add_le_add ht hr)
    refine (mul_le_mul_of_nonneg_left ha hM.le).trans_eq ?_
    unfold D
    field_simp
    ring
  change expect Y ((path β ρ w h).U h⁻¹ r t (ψ h)) < η
  have hs' : ‖Y (ψ h)‖ < η/2 := hs
  linarith only [(abs_le.mp (he.trans hv)).2,le_trans (le_abs_self _) he',hs']

/-- For translation-fixed launch data, every bounded jointly continuous invariant symbol
    has its launch value on the restarted states, in the joint limit (h,r,t) → (0+,0,0).
    No derivative bounds are required of this symbol. -/
theorem reading (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hp : Localized α ψ) (ha : Fixed α) (F : ℝ → Detector)
    (hc : Continuous (fun z : ℝ × Labels => (F z.1).value z.2)) {C : ℝ}
    (hb : ∀ t z, |(F t).value z| ≤ C) (hη : 0 < η) :
    Near (fun h r t =>
      let x := state β ρ w ψ h r t
      ‖((F t).dilate (Real.sqrt h)).act x - ((F 0).value α : ℂ) • x‖ < η) := by
  let y := (F 0).value α
  have hU := hc.continuousAt (x:=(0,α)) (Metric.ball_mem_nhds _ (half_pos hη))
  rw [nhds_prod_eq] at hU
  obtain ⟨V,hV,U,hU,hsub⟩ := Filter.mem_prod_iff.mp hU
  obtain ⟨d,hd,hT⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨S,H,B,b,hb',hg,hl,_,hz,hn,hu⟩ := cylinder ha hU
  let M := C + |y| + 1
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 α)
  have hM : 0 < M := by unfold M; positivity
  let k := M^2 / b
  have hk : 0 < k := by unfold k; positivity
  have hk' : 0 < (η^2 - (η/2)^2)/k :=
    div_pos (by nlinarith [sq_pos_of_pos hη]) hk
  refine ((cylinder_drift β ρ w hp hg hl hz hk').and
    ((Near.time (half_pos hd)).and (Near.planck (q:=fun h => 0 < h)
      self_mem_nhdsWithin))).mono ?_
  rintro h r t ⟨he,ht,hh⟩
  have hv : t ∈ V := hT (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact ht.trans_lt (half_lt_self hd))
  let x := state β ρ w ψ h r t
  have hn' : ‖x.val‖ ≤ 1 := (state_norm hp hh).le
  have hs := (B.dilate (Real.sqrt h)).toProbe.centered_bound
    ((F t).dilate (Real.sqrt h)).toProbe y hn' (M:=M) (ε:=η/2) hb'
    (fun z => hn (Real.sqrt h • z)) (fun z =>
      (abs_sub _ _).trans ((add_le_add_right (hb t (Real.sqrt h • z)) |y|).trans
        (le_add_of_nonneg_right zero_le_one))) (fun z hZ => by
          have hc' : dist ((F t).value (Real.sqrt h • z)) y < η/2 :=
            hsub (show (t,Real.sqrt h • z) ∈ V ×ˢ U from ⟨hv,hu _ hZ⟩)
          rw [Real.dist_eq] at hc'
          exact hc'.le)
  have hh' := (lt_div_iff₀' hk).mp he
  change ‖((F t).dilate (Real.sqrt h)).act x - (y:ℂ) • x‖^2 ≤
    k * expect (B.dilate (Real.sqrt h)).act x + (η/2)^2 at hs
  exact lt_of_pow_lt_pow_left₀ 2 hη.le (hs.trans_lt (by
    exact (lt_sub_iff_add_lt.mp hh')))

#print axioms cylinder_drift
#print axioms reading
end ADM.Slice.Restart
