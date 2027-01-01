import TorusCanonicalSuccessiveImpact
/-! # A pure preparation with two correlated ports -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}


variable {V W : Device} {x : Fock.Space}

private theorem norm_on (hv : V ∈ unitary Device) (x : Fock.Space) :
    ‖V x‖ = ‖x‖ :=
  V.norm_map_iff_adjoint_comp_self.mpr (by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact (unitary.mem_iff.mp hv).1) _

theorem port_norm (hw : W ∈ unitary Device) (i : Fin 2) (x : Fock.Space) :
    ‖fork W i x‖ ≤ ‖x‖ := by
  have hi := (fork_complete hw).iso x
  have hm := Finset.single_le_sum (f:=fun i => ‖fork W i x‖^2) (s:=Finset.univ)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq (hm.trans_eq hi) (norm_nonneg _)

private theorem swap_ports (ha : V * W = -(W * V)) (x : Fock.Space) :
    fork W 0 (V x) = V (fork W 1 x) ∧ fork W 1 (V x) = V (fork W 0 x) := by
  constructor
  · rw [fork_plus,fork_minus,map_smul,map_sub,← ContinuousLinearMap.mul_apply V W,
      ha,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,sub_neg_eq_add]
  rw [fork_minus,fork_plus,map_smul,map_add,← ContinuousLinearMap.mul_apply V W,
    ha,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,sub_eq_add_neg]

/-- V changes the sign of W. The two terms x and Vx are consequently close
to opposite ports of the same test W. This is a pure superposition. -/
theorem polar (hv : V ∈ unitary Device) (ha : V * W = -(W * V))
    (he : ‖W x - x‖ < 1/32) :
    ‖fork W 0 (x+V x) - x‖ < 1/32 ∧ ‖fork W 1 (x+V x) - V x‖ < 1/32 ∧
    ‖fork W 1 x‖ < 1/64 ∧ ‖fork W 0 (V x)‖ < 1/64 := by
  have h₁ : ‖fork W 1 x‖ < 1/64 := by
    rw [fork_minus,norm_smul,norm_div,norm_one,Complex.norm_ofNat,norm_sub_rev]
    linarith
  have h₀ : ‖fork W 0 x - x‖ < 1/64 := by
    rw [fork_plus,show (1/2:ℂ) • (x + W x) - x = (1/2:ℂ) • (W x - x) by module,
      norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    linarith
  have h' := (swap_ports ha x).1
  have h'' : ‖fork W 0 (V x)‖ < 1/64 := by rw [h',norm_on hv]; exact h₁
  refine ⟨?_,?_,h₁,h''⟩
  · rw [map_add,add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith only [h₀,h''])
  rw [map_add,(swap_ports ha x).2,add_sub_assoc,← map_sub]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_on hv]
  linarith only [h₀,h₁]

/-- A quantitative gap between the matching and mismatching outcomes. -/
structure Linked (f : Fin 2 → Fin 2 → ℝ) : Prop where
  left : 1/8 < f 0 0
  right : 1/8 < f 1 1
  upper : f 0 1 < 1/64
  lower : f 1 0 < 1/64

/-- This state belongs to the unrestricted Fock space. No particle cap is
imposed on the input or either intermediate state. -/
theorem correlated (hv : V ∈ unitary Device) (hw : W ∈ unitary Device)
    (ha : V * W = -(W * V)) (hx : ‖x‖ = 1) (he : ‖W x - x‖ < 1/32) :
    ∃ z : Fock.Space, ‖z‖ = 1 ∧ Linked (fun i j => ‖fork W j (fork W i z)‖^2) := by
  let y := x + V x
  obtain ⟨hu,hd,h₁,h₂⟩ := polar hv ha he
  have hV := (norm_on hv x).trans hx
  have h₀ : 3/4 < ‖fork W 0 y‖ := by
    have hk := abs_norm_sub_norm_le (fork W 0 y) x
    change ‖fork W 0 y - x‖ < 1/32 at hu
    linarith only [hx,(abs_le.mp hk).1,hu]
  have h₀' : 3/4 < ‖fork W 1 y‖ := by
    have hk := abs_norm_sub_norm_le (fork W 1 y) (V x)
    change ‖fork W 1 y - V x‖ < 1/32 at hd
    linarith only [hV,(abs_le.mp hk).1,hd]
  have h₃ : 3/4 < ‖y‖ := h₀.trans_le (port_norm hw _ _)
  have h₄ : ‖y‖ ≤ 2 := by
    unfold y
    exact (norm_add_le _ _).trans (by rw [hx,hV];norm_num)
  have hpos : 0 < ‖y‖ := by linarith only [h₃]
  have off (i j : Fin 2) (z : Fock.Space) (ha₀ : ‖fork W i y - z‖ < 1/32)
      (ha₁ : ‖fork W j z‖ < 1/64) :
      ‖fork W j (fork W i y)‖ < 1/16 := by
    have hb := port_norm hw j (fork W i y - z)
    rw [map_sub] at hb
    linarith only [(abs_le.mp (abs_norm_sub_norm_le
      (fork W j (fork W i y)) (fork W j z))).2,hb,ha₀,ha₁]
  have ho₁ := off 0 1 x hu h₁
  have ho₂ := off 1 0 (V x) hd h₂
  let z := (‖y‖:ℂ)⁻¹ • y
  have hn : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hpos,inv_mul_cancel₀ hpos.ne']
  have prob (i j : Fin 2) : ‖fork W j (fork W i z)‖^2 = ‖fork W j (fork W i y)‖^2 / ‖y‖^2 := by
    unfold z
    rw [map_smul,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hpos,mul_pow,inv_pow,div_eq_mul_inv,mul_comm]
  have hmin : (3/4:ℝ)^2 < ‖y‖^2 := by nlinarith only [h₃]
  have hmax : ‖y‖^2 ≤ (2:ℝ)^2 := by gcongr
  have hdim (i j : Fin 2) (hh : ‖fork W j (fork W i y)‖ < 1/16) :
      ‖fork W j (fork W i y)‖^2 < (1/16:ℝ)^2 := by
    nlinarith only [hh,norm_nonneg (fork W j (fork W i y))]
  have hsq₁ := hdim 0 1 ho₁
  have hsq₂ := hdim 1 0 ho₂
  have ha₀ := (fork_complete hw).iso (fork W 0 y)
  have ha₁ := (fork_complete hw).iso (fork W 1 y)
  rw [Fin.sum_univ_two] at ha₀ ha₁
  refine ⟨z,hn,?_,?_,?_,?_⟩
  · rw [prob,lt_div_iff₀ (sq_pos_of_pos hpos)]
    nlinarith only [hmax,h₀,hsq₁,ha₀]
  · rw [prob,lt_div_iff₀ (sq_pos_of_pos hpos)]
    nlinarith only [hmax,h₀',hsq₂,ha₁]
  · rw [prob,div_lt_iff₀ (sq_pos_of_pos hpos)]
    linarith only [hsq₁,hmin]
  rw [prob,div_lt_iff₀ (sq_pos_of_pos hpos)]
  linarith only [hsq₂,hmin]

#print axioms port_norm
#print axioms polar
#print axioms correlated

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
