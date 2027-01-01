import TorusCanonicalAutonomousGuarantee
import TorusCanonicalTriggerGuardState
/-! # Vector-valued stopping law, including the signal left after the second intervention -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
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
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


open scoped Classical
variable (R : Protocol P L Y) (h : ℝ) (k : ℕ)

/-- Place a proposed terminal signal on the completed record fibres,
retaining the coherent scalar counter amplitude of each fibre. -/
def payload (Z : Reports R h k → System) : ∀ j, Bank (cells R h k j)
  | .inl _ => 0
  | .inr _ => WithLp.toLp 2 Z

def deposit (u' : Face (bits k) → ℂ) (Z : Reports R h k → System) : Console R h k :=
  WithLp.toLp 2 (fun S => u' S • payload R h k Z (layer k S.card))

private theorem slot_gap (Z : Reports R h k → System)
    (V : Pathway (cells R h k)) (u₀ : System) (j : Step k) (α : ℂ) :
    ‖α • V j u₀ - α • payload R h k Z j‖^2 =
    if j = .inr () then ‖α‖^2 * ∑ o, ‖V (.inr ()) u₀ o - Z o‖^2
      else ‖α‖^2 * ‖u₀‖^2 := by
  rw [←smul_sub,norm_smul,mul_pow]
  rcases j with j|⟨⟩
  · simp only [payload,sub_zero,LinearIsometry.norm_map,reduceCtorEq,if_false]
  rw [if_pos rfl,PiLp.norm_sq_eq_of_L2]
  rfl

theorem spread_gap (V : Pathway (cells R h k)) (u₀ : System)
    (u' : Face (bits k) → ℂ) (Z : Reports R h k → System) :
    ‖spread (stages V (layer k) (bits k)) u₀ u' - deposit R h k u' Z‖^2 =
    working (height k) u' * ‖u₀‖^2 +
    finished (height k) u' * ∑ o, ‖V (.inr ()) u₀ o - Z o‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,working,finished,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine (slot_gap R h k Z V u₀ (layer k S.card) (u' S)).trans ?_
  simp only [at_end]
  split <;> simp

theorem accurate_gap {R : Protocol P L Y} {h : ℝ} {k : ℕ} (base : Reading a)
    {u' : Face (bits k) → ℂ} {p' : ℝ} (hu : Binomial u' p') (hp : p' ∈ Icc (1/2:ℝ) 1)
    (hx : ‖x‖ = 1) (hh : Accurate R n q d y h β r t l v k g f x ε) :
    ‖compiled R n q d y h β r t l v k g f base x u' - deposit R h k u' (post R q d y h β r t l v k g f x)‖^2 <
      ceiling k + (8*ε + 2*ε^2) := by
  rw [compiled,spread_gap,R.live_norm,hx,one_pow,mul_one]
  refine add_lt_add_of_le_of_lt (working_bound hu hp) ?_
  simp_rw [trace_end]
  exact lt_of_le_of_lt (mul_le_of_le_one_left
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (finished_unit hu _).2) hh.guard_state

#print axioms spread_gap
#print axioms accurate_gap

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
