import TorusCanonicalSpectator
import TorusCanonicalCausal

/-! # Finite instruments with a coherent two-port test -/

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

section General
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : ι → H →L[ℂ] H} {B : κ → H →L[ℂ] H} {U : H →L[ℂ] H}

def Complete (A : ι → H →L[ℂ] H) : Prop := ∑ i, star (A i) * A i = 1

theorem Complete.iso (ha : Complete A) (x : H) : ∑ i, ‖A i x‖^2 = ‖x‖^2 := by
  have h (T : H →L[ℂ] H) : ‖T x‖^2 = (⟪x,(star T*T) x⟫_ℂ).re := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
  simp_rw [h]
  rw [← Complex.re_sum,← inner_sum,← ContinuousLinearMap.sum_apply,
    show ∑ i, star (A i)*A i = 1 from ha,ContinuousLinearMap.one_apply]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem Complete.thenDo (ha : Complete A) (hb : Complete B) :
    Complete (fun p : ι × κ => B p.2 * A p.1) := by
  unfold Complete at *
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ha
  simp only [star_mul,mul_assoc]
  simp_rw [← mul_assoc (star (B _)) (B _) (A i),← Finset.mul_sum,← Finset.sum_mul,hb,one_mul]

/-- Coherently interfere a bounded system unitary with the identity. -/
def fork (U : H →L[ℂ] H) (i : Fin 2) : H →L[ℂ] H :=
  if i = 0 then (1/2:ℂ) • (1+U) else (1/2:ℂ) • (1-U)

omit [CompleteSpace H] in
theorem fork_plus (U : H →L[ℂ] H) (x : H) : fork U 0 x = (1/2:ℂ) • (x + U x) := by
  rw [fork,if_pos rfl];rfl

omit [CompleteSpace H] in
theorem fork_minus (U : H →L[ℂ] H) (x : H) : fork U 1 x = (1/2:ℂ) • (x - U x) := by
  rw [fork,if_neg (by decide : (1:Fin 2) ≠ 0)];rfl

theorem fork_complete (hu : U ∈ unitary (H →L[ℂ] H)) : Complete (fork U) := by
  unfold Complete
  rw [Fin.sum_univ_two]
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_left ℂ fun y => ?_
  have h : ⟪U y,U x⟫_ℂ = ⟪y,x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply,(unitary.mem_iff.mp hu).1,ContinuousLinearMap.one_apply]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,fork_plus,fork_minus,
    inner_smul_left,inner_smul_right,inner_add_left,inner_sub_left,inner_sub_right,
    h,map_div₀,map_one,map_ofNat]
  ring

omit [CompleteSpace H] in
theorem fork_transfer {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T : G →L[ℂ] G) (U : H →L[ℂ] H) (I : G →ₗᵢ[ℂ] H) (x : G) (i : Fin 2) :
    ‖fork U i (I x) - I (fork T i x)‖ = ‖U (I x) - I (T x)‖ / 2 := by
  fin_cases i
  · change ‖fork U 0 _ - I (fork T 0 x)‖ = _
    rw [fork_plus,fork_plus,map_smul,map_add,← smul_sub,add_sub_add_left_eq_sub,
      norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    ring
  change ‖fork U 1 _ - I (fork T 1 x)‖ = _
  rw [fork_minus,fork_minus,map_smul,map_sub,← smul_sub,sub_sub_sub_cancel_left,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat,norm_sub_rev (I (T x))]
  ring

end General

def outcome {ι : Type} (A : ι → End) (i : ι) : End := star (A i) * A i

theorem born {ι : Type} (A : ι → End) (i : ι) (x : ↥neutral) :
    ev x (outcome A i) = ‖A i x‖^2 := by
  rw [ev_eq,outcome,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem Complete.valid {ι : Type} [Fintype ι] {A : ι → End} (ha : Complete A) :
    IsPOVM (fun i => outcome A ((Fintype.equivFin ι).symm i)) := by
  refine ⟨fun i => ?_,fun i x => ?_,((Fintype.equivFin ι).symm.sum_comp (outcome A)).trans ha⟩
  · unfold IsSelfAdjoint outcome
    generalize A ((Fintype.equivFin ι).symm i) = T
    exact (star_mul (star T) T).trans (congrArg (fun B : End => star T * B) (star_star T))
  · rw [born];exact sq_nonneg _

#print axioms Complete.iso
#print axioms Complete.thenDo
#print axioms fork_plus
#print axioms fork_minus
#print axioms fork_complete
#print axioms fork_transfer
#print axioms born
#print axioms Complete.valid

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
