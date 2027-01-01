import TorusCanonicalSuccessiveModel
import TorusCanonicalSuccessiveExchange
/-! # A disturbance surviving the loss of the first record -/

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

def marginal (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) (x : Fock.Space) := ∑ i, law q d y s c r t l v x i 0

/-- If the kicks anticommute, forgetting the first port makes the second
port exactly unbiased for *every* unit input. -/
theorem half {U V : Device} (hu : U ∈ unitary Device) (hv : V ∈ unitary Device)
    (ha : U * V = -(V * U)) {x : Fock.Space} (hx : ‖x‖ = 1) :
    ∑ i, ‖fork V 0 (fork U i x)‖^2 = 1/2 := by
  have hg : ‖U (fork V 1 x)‖ = ‖fork V 1 x‖ :=
    U.norm_map_iff_adjoint_comp_self.mpr (by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact (unitary.mem_iff.mp hu).1) _
  have ho : fork V 0 (U x) = U (fork V 1 x) := by
    rw [fork_plus,fork_minus,map_smul,map_sub,← ContinuousLinearMap.mul_apply U V,
      ha,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,sub_neg_eq_add]
  have hp := (fork_complete hv).iso x
  rw [Fin.sum_univ_two,hx,one_pow] at hp
  rw [Fin.sum_univ_two,fork_plus U,fork_minus U,map_smul,map_smul,map_add,map_sub,ho,
    norm_smul,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have h := parallelogram_law_with_norm ℂ (fork V 0 x) (U (fork V 1 x))
  rw [hg] at h
  linarith only [hp,h]

theorem idle {V : Device} (hv : V ∈ unitary Device)
    {x : Fock.Space} (hx : ‖x‖ = 1) (he : ‖V x - x‖ < 1) :
    3/4 < ∑ i, ‖fork V 0 (fork (1:Device) i x)‖^2 := by
  have e₀ : fork (1:Device) 0 x = x := by
    rw [fork_plus,ContinuousLinearMap.one_apply,← two_smul ℂ x,smul_smul]
    norm_num
  have e₁ : fork (1:Device) 1 x = 0 := by
    rw [fork_minus,ContinuousLinearMap.one_apply,sub_self,smul_zero]
  rw [Fin.sum_univ_two,e₀,e₁,map_zero,norm_zero]
  have hp := (fork_complete hv).iso x
  rw [Fin.sum_univ_two,hx,one_pow,fork_minus,norm_smul,norm_div,norm_one,Complex.norm_ofNat,
    norm_sub_rev] at hp
  nlinarith [norm_nonneg (V x-x)]

theorem mild (q : Profile σ) (d : Slot) (y : X) (η : ℝ) (hK : IsCompact K) :
    ∃ v : ℝ, v ≠ 0 ∧ ∀ x ∈ K, ‖pairKick q d y v η x - x‖ < 1 := by
  let f (z : ℝ × Fock.Space) := ‖pairKick q d y z.1 η z.2 - z.2‖
  have hf : Continuous f := by
    have he := (Fock.Pulse.localUnitary_joint q d).comp
      (show Continuous (fun z : ℝ × Fock.Space => (-z.1,η,y,z.2)) from by fun_prop)
    have hf₀ := (Fock.Pulse.localUnitary_joint q d).comp
      (continuous_fst.prodMk ((continuous_const (y:=η)).prodMk
        ((continuous_const (y:=(0:X))).prodMk he)))
    simp only [Function.comp_def] at hf₀
    unfold f pairKick
    simp only [ContinuousLinearMap.mul_apply]
    exact (hf₀.sub continuous_snd).norm
  have h0 : ∀ x : Fock.Space, f (0,x) = 0 := by
    intro x
    simp only [f,pairKick,neg_zero,Fock.Pulse.localUnitary,Fock.Pulse.U_zero,mul_one,
      ContinuousLinearMap.one_apply,sub_self,norm_zero]
  obtain ⟨n,hn⟩ := (Spectrum.small_compact
    tendsto_one_div_add_atTop_nhds_zero_nat hK hf h0 zero_lt_one).exists
  exact ⟨1 / ((n:ℝ)+1),by positivity,hn⟩

#print axioms half
#print axioms idle
#print axioms mild

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
