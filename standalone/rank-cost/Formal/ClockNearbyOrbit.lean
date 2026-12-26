import Formal.ClockLocalResponse

/-!
The readout needs coherent control only near one chosen site on
each ring. Conditional states obey the full original equation for
any mixture of the two directions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Complex (I)

def localRun (b : Bool) (n q : ℕ) [NeZero n] [Fact (2 < n)] (s : ℝ) :=
  state (rest n q) (travel b n q) (fractionSeen n * rotation (spacing n) s)

def localOrbit (p : ℝ) (n q : ℕ) [NeZero n] [Fact (2 < n)] (s : ℝ) :=
  mix p (localRun false n q s) (localRun true n q s)

def nearbyRead (p : ℝ) (q : ℕ) (t : ZMod n) :=
  mix p (nearState false q t) (nearState true q t)

def observed (p : ℝ) (q : ℕ) [NeZero q] (t : ZMod n) :=
  mix p ((nearbyMeter n q).post t (joint false n q)) ((nearbyMeter n q).post t (joint true n q))

variable (p : ℝ) (t j : ZMod n) (e : (n:ZMod q) ≠ 0)

omit [NeZero q] in
theorem local_samples : localOrbit p n q (instant false t) = nearbyRead p q t := by
  rw [localOrbit,localRun,localRun,read_phase]; rfl

include e
theorem probe_solves (b : Bool) : Solves (localRun b n q) := by
  intro τ x y
  let g := rest n q
  let h := travel b n q
  have k := (((rotate_derivative (spacing n) τ).const_mul (fractionSeen n:ℂ)).mul_const
    (projector g h x y)).const_add (projector g g x y + projector h h x y)
  have a := (rotate_derivative (-spacing n) τ).const_mul (fractionSeen n:ℂ)
  have d := (k.add (a.mul_const (projector h g x y))).div_const 2
  unfold localRun
  rw [generator b e]
  simp only [state,map_mul,flip_time,Complex.conj_ofReal]
  convert d using 1
  unfold g h
  rw [Complex.ofReal_neg]
  ring

theorem local_solves : Solves (localOrbit p n q) :=
  mixture_solves _ _ _ (probe_solves e false) (probe_solves e true)

theorem local_readout (x y : Basis n q) :
    (n:ℂ) * observed p q t x y = nearbyRead p q t x y := by
  rw [observed,nearbyRead,mix,mix,← local_post t false e,← local_post t true e]
  ring

theorem local_law :
    (nearbyMeter n q).outcome j (nearbyRead p q t) = (nearLaw t j:ℂ) := by
  unfold nearbyRead mix
  rw [Meter.outcome_linear,local_predict t false e,local_predict t true e]
  ring

theorem local_joint :
    (nearbyMeter n q).outcome j (observed p q t) = (↑(nearLaw t j / (n:ℝ)):ℂ) := by
  let D := observed p q t
  have h : (fun x y => (n:ℂ)*D x y + 0*D x y) = nearbyRead p q t := by
    funext x y; rw [zero_mul,add_zero]; exact local_readout p t e x y
  have k := local_law p t j e
  rw [← h,Meter.outcome_linear,zero_mul,add_zero] at k
  rw [Complex.ofReal_div,Complex.ofReal_natCast,eq_div_iff (by exact_mod_cast NeZero.ne n),mul_comm]
  exact k

theorem local_total : (∑ j, (nearbyMeter n q).outcome j (observed p q t)) = 1/(n:ℂ) := by
  have k : ∑ j, phase false (t-j) = 0 := by
    simp only [phase_sub,← mul_sum,← map_sum,phase_total,map_zero,mul_zero]
  have a : ∑ j, nearLaw t j = 1 := by
    simp only [nearLaw,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      ZMod.card,mul_one,← mul_sum,← Complex.re_sum,k,Complex.zero_re,mul_zero,add_zero]
    exact div_self (by exact_mod_cast NeZero.ne n)
  simp only [local_joint p t _ e,← Complex.ofReal_sum,← sum_div,a,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_natCast]

theorem nearby_clock : Follows (nearbyRead (n:=n) p q) ∧
    Function.Injective (nearbyRead (n:=n) p q) := by
  constructor
  · refine ⟨localOrbit p n q,local_solves p e,?_,fun t => ⟨instant false t,local_samples p t⟩⟩
    have k : instant false (0:ZMod n) = 0 := by simp [instant]
    rw [← k,local_samples]
  intro i j d
  have r := local_law p i j e
  rw [d,local_law p j j e] at r
  have h := Complex.ofReal_injective r
  rw [nearLaw,nearLaw,div_left_inj' (by exact_mod_cast NeZero.ne n),add_right_inj,
    mul_right_inj' (sq_pos_of_pos seen_pos).ne'] at h
  exact (peak i j).mp (by rw [commonLaw,commonLaw,h])

end ClockNetwork.Resonance
