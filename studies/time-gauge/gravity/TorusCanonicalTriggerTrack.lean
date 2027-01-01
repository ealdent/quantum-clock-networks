import TorusCanonicalTriggerMonitor
/-! # Cumulative state disturbance before a first crossing -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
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
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g f : ℕ → Reading a}

private def resumeAt (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame)
    (r : Reading a) (k : ℕ) (g : ℕ → Reading a) (i : R.Tape h) :
    Option (Logs R h k) → End
  | none => if r.val ≤ L.display i then 1 else 0
  | some z => if r.val ≤ L.display i then 0 else
      monitor R h β r k (tail g) z * Successive.move ρ w h β (g 0) (g 1)

private theorem next_iso (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame)
    (r : Reading a) (k : ℕ) (g : ℕ → Reading a) (i : R.Tape h) (u' : ↥neutral) :
    ∑ z, ‖resumeAt R h β r k g i z u'‖^2 = ‖u'‖^2 := by
  rw [Fintype.sum_option]
  by_cases hi : r.val ≤ L.display i
  · simp [resumeAt,hi]
  simp only [resumeAt,if_neg hi,ContinuousLinearMap.zero_apply,norm_zero,
    zero_pow (by decide : 2 ≠ 0),zero_add,ContinuousLinearMap.mul_apply]
  rw [(monitor_complete R h β r k (tail g)).iso,move_norm]

private theorem monitor_eq (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame)
    (r : Reading a) (k : ℕ) (g : ℕ → Reading a) (i : R.Tape h)
    (z : Option (Logs R h k)) (u' : ↥neutral) :
    monitor R h β r (k+1) g (i,z) u' = resumeAt R h β r k g i z (tape R h i u') := by
  cases z <;> by_cases hi : r.val ≤ L.display i <;>
    simp [monitor,resumeAt,hi]

def model (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame)
    (r : Reading a) (k : ℕ) (g : ℕ → Reading a) (x : Fock.Space) (z : Logs R h k) :=
  amplitude R h r k g z • Successive.seat R h β (g (mark z)) x

private theorem cost_tape (R : Protocol P L Y) (h : ℝ) :
    ((R.steps h:ℝ) * (10 * (2 / Spectrum.displacement (R.steps h))))^2 ≤
      R.loss h ^ 2 := by
  have hp := displacement_pos (R.steps h)
  apply pow_le_pow_left₀ (by positivity)
  unfold Protocol.loss
  nlinarith only [show 0 ≤ (R.steps h:ℝ) * (2 / Spectrum.displacement (R.steps h)) by
    positivity,one_div_pos.mpr hp]

theorem monitor_close (H : Near R n q d y C h) (hm : Pair.Matched s β)
    (hx : x ∈ Y) (r : Reading a) (k : ℕ) (g : ℕ → Reading a) :
    ∑ z, ‖monitor R h β r k g z (Successive.seat R h β (g 0) x) -
      model R h β r k g x z‖^2 ≤ ((k:ℝ) * R.loss h)^2 := by
  have h0 := loss_nonneg R h
  induction k generalizing g with
  | zero => rw [sum_initial]; simp [monitor,model,amplitude,mark]
  | succ k ih =>
    let a₀ := Successive.seat R h β (g 0) x
    let right (i : R.Tape h) := amp R h (g 0) i • a₀
    let mid (z : Logs R h (k+1)) := resumeAt R h β r k g z.1 z.2 (right z.1)
    have h₁ : ∑ z, ‖monitor R h β r (k+1) g z a₀ - mid z‖^2 ≤ R.loss h^2 := by
      rw [sum_step]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_)
        ((H.tape hm hx (g 0)).trans (cost_tape R h))
      have he := next_iso R h β r k g i (tape R h i a₀ - right i)
      rw [Fintype.sum_option] at he
      simp only [mid,monitor_eq,← map_sub]
      exact he.le
    have h₂ : ∑ z, ‖mid z - model R h β r (k+1) g x z‖^2 ≤
        ((k:ℝ) * R.loss h)^2 := by
      rw [sum_step]
      calc
        _ ≤ ∑ i, R.law h (g 0) i * ((k:ℝ) * R.loss h)^2 := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : r.val ≤ L.display i
          · simp only [mid,resumeAt,model,mark,amplitude,if_pos hi,right,a₀,
              ContinuousLinearMap.one_apply,ContinuousLinearMap.zero_apply,
              zero_smul,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
              Finset.sum_const_zero,add_zero]
            exact mul_nonneg (R.law_nonneg ..) (sq_nonneg _)
          simp only [mid,resumeAt,model,mark,amplitude,if_neg hi,right,a₀,
            ContinuousLinearMap.zero_apply,zero_smul,smul_zero,sub_self,norm_zero,
            zero_pow (by decide : 2 ≠ 0),zero_add,ContinuousLinearMap.mul_apply,map_smul,
            move_seat,mul_smul,← smul_sub,norm_smul,mul_pow ‖amp R h (g 0) i‖,amp_sq,← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (ih (tail g)) (R.law_nonneg ..)
        _ = _ := by rw [← Finset.sum_mul,R.law_total,one_mul]
    exact (triangle h0 (by positivity) h₁ h₂).trans_eq (by push_cast;ring)

#print axioms monitor_close

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
