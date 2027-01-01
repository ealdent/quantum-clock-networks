import TorusOrbitFlowDecode

/-! # Structural reason why the actual clip can be inverted near the reference -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open TorusAtlas.Clip (Slots slots bound_hom bound_wave rawQ rawP encode qr sumLabel diffLabel
  sqLength pair single factor radial radial_ge identity_on)
open LatticeCharge (Site idx)
open LatticeAtlas (envelope envelope_pos)
open AntiWick.Infinite


theorem clipped_small {x y : ℝ} (ha : 0 < a) (hx : |x| ≤ a/4) (hy : |y - x| < a/16) :
    y^2 < a^2/8 := by
  have h : |y| ≤ 5*a/16 := by linarith [abs_sub_abs_le_abs_sub y x]
  have e := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at e
  nlinarith [sq_pos_of_pos ha]

theorem single_recover (ha : 0 < a) {y : ℝ} (h : (single a y)^2 < a^2/8) :
    single a y = y := by
  by_cases hy : y^2 ≤ a^2/4
  · exact identity_on ha hy y
  rw [single,radial,mul_pow] at h
  linarith [radial_ge ha (le_of_not_ge hy),sq_nonneg a]

theorem pair_recover (ha : 0 < a) {y : TorusAtlas.Clip.Plane}
    (h : ∀ k, (TorusAtlas.Clip.pair a y k)^2 < a^2/8) (i : Fin 2) : TorusAtlas.Clip.pair a y i = y i := by
  by_cases hy : sqLength y ≤ a^2/4
  · exact identity_on ha hy _
  have e : sqLength (TorusAtlas.Clip.pair a y) < a^2/4 := by
    unfold sqLength
    linarith [h 0,h 1]
  rw [show sqLength (TorusAtlas.Clip.pair a y) = TorusAtlas.Clip.factor (sqLength y/a^2)^2 * sqLength y by
    simp only [sqLength,TorusAtlas.Clip.pair,radial,mul_pow,mul_add]] at e
  exact (e.not_ge (radial_ge ha (le_of_not_ge hy))).elim

variable {ι : Type*} {L : Filter ι} {x p : ι → Coord} {z : ι → Labels}

theorem unclipped (ha : 0 < a) (v : ι → Slots)
    (hx : ∀ j, ‖x j‖ ≤ a/4)
    (h : Tendsto (fun j => slots (TorusAtlas.Clip.bound ha (v j)) - slots (x j)) L (𝓝 0)) :
    Tendsto (fun j => v j - slots (x j)) L (𝓝 0) := by
  refine Tendsto.prodMk_nhds ?_ ?_
  · refine tendsto_pi_nhds.mpr fun g => ?_
    have hd : Tendsto (fun j => single a ((v j).1 g) - (x j).1 g) L (𝓝 0) :=
      ((show Continuous (fun s : Slots => s.1 g) from
        (continuous_apply _).comp continuous_fst).tendsto 0).comp h
    refine hd.congr' ?_
    filter_upwards [hd.eventually (Metric.ball_mem_nhds (0:ℝ)
      (show 0 < a/16 by positivity))] with j hj
    have he := Metric.mem_ball.mp hj
    rw [Real.dist_eq,sub_zero] at he
    have h₁ := (norm_le_pi_norm (x j).1 g).trans ((norm_fst_le _).trans (hx j))
    rw [Real.norm_eq_abs] at h₁
    exact congrArg (· - (x j).1 g) (single_recover ha (clipped_small ha h₁ he))
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
    have hd (r : Fin 2) : Tendsto (fun j => TorusAtlas.Clip.pair a ((v j).2 i) r - (x j).2 (idx i r)) L (𝓝 0) :=
      ((show Continuous (fun s : Slots => s.2 i r) from
        (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)).tendsto 0).comp h
    have hb : ∀ᶠ j in L, ∀ r, (TorusAtlas.Clip.pair a ((v j).2 i) r)^2 < a^2/8 := by
      refine eventually_all.mpr fun r => ?_
      filter_upwards [(hd r).eventually (Metric.ball_mem_nhds (0:ℝ)
        (show 0 < a/16 by positivity))] with j hj
      have he := Metric.mem_ball.mp hj
      rw [Real.dist_eq,sub_zero] at he
      have h₁ := ((x j).2.norm_coe_le_norm (idx i r)).trans ((norm_snd_le _).trans (hx j))
      rw [Real.norm_eq_abs] at h₁
      exact clipped_small ha h₁ he
    exact (hd k).congr' (hb.mono fun j hj =>
      congrArg (· - (x j).2 (idx i k)) (pair_recover ha hj k))

theorem unclipped_labels (ha : 0 < a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hx : ∀ j, ‖x j‖ ≤ a/4) (hp : ∀ j, ‖p j‖ ≤ a/4)
    (hq : Tendsto (fun j => slots (TorusAtlas.Clip.bound ha (rawQ β ρ 1 (z j))) -
      slots (x j)) L (𝓝 0))
    (hm : Tendsto (fun j => slots (TorusAtlas.Clip.bound ha (rawP β ρ 1 (z j))) -
      slots (p j)) L (𝓝 0)) :
    Tendsto (fun j => z j - Packet.Chart.canonical β ρ (x j) (p j)) L (𝓝 0) := by
  have hd := (unclipped ha _ hx hq).prodMk_nhds (unclipped ha _ hp hm)
  have hc := ((readCircular_continuous β ρ).tendsto _).comp hd
  have e : readCircular β ρ 0 0 = 0 := by
    simpa using readCircular_sub β ρ 0 0 0 0
  simpa only [Function.comp_def,e,readCircular_sub,readCircular_raw,readCircular_slots] using hc

#print axioms unclipped_labels
end ADM.Quantum.Osgood
