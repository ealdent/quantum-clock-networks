import Formal.ClockCommonLaw

/-!
Replacing only the readout can restore a common Hamiltonian
orbit. A fixed all-ring measurement uses the same duration at every
site for all possible preparation mixtures.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Complex (I)
variable (p : ℝ)

theorem bracket_mix (D E : Twin (Basis n q)) (x y : Basis n q) :
    bracket (mix p D E) x y =
      p * bracket D x y + (1-(p:ℂ)) * bracket E x y := by
  unfold bracket leftAction rightAction mix
  simp only [linear,map_add,map_mul,starRingEnd_self_apply]
  ring

theorem mixture_solves (D E : ℝ → Twin (Basis n q)) (d : Solves D) (a : Solves E) :
    Solves (fun τ => mix p (D τ) (E τ)) := by
  intro τ x y
  have k := ((d τ x y).const_mul (p:ℂ)).add ((a τ x y).const_mul (1-(p:ℂ)))
  rw [bracket_mix]
  convert k using 1
  ring

def running (b : Bool) (n q : ℕ) [NeZero n] [Fact (2 < n)] (s : ℝ) :=
  state (rest n q) (travel b n q) (half * rotation (spacing n) s)

def sharedOrbit (p : ℝ) (n q : ℕ) [NeZero n] [Fact (2 < n)] (s : ℝ) :=
  mix p (running false n q s) (running true n q s)

omit [NeZero q] in
theorem running_read (b : Bool) (t : ZMod n) :
    running b n q (instant false t) = togetherAt b q t := by
  rw [running,read_phase]; rfl

variable (e : (n:ZMod q) ≠ 0)
include e

theorem running_solves (b : Bool) : Solves (running b n q) := by
  intro τ x y
  let g := rest n q
  let h := travel b n q
  have k := (((rotate_derivative (spacing n) τ).const_mul half).mul_const
    (projector g h x y)).const_add (projector g g x y + projector h h x y)
  have a := (rotate_derivative (-spacing n) τ).const_mul (conj half)
  have d := (k.add (a.mul_const (projector h g x y))).div_const 2
  unfold running
  rw [generator b e]
  simp only [state,map_mul,flip_time]
  convert d using 1
  unfold g h
  rw [Complex.ofReal_neg]
  ring

theorem shared_solves : Solves (sharedOrbit p n q) :=
  mixture_solves _ _ _ (running_solves e false) (running_solves e true)

omit e [NeZero q] in
theorem shared_samples (t : ZMod n) : sharedOrbit p n q (instant false t) = decoded p q t := by
  rw [sharedOrbit,running_read,running_read]; rfl

theorem recovered : Follows (decoded (n:=n) p q) := by
  refine ⟨sharedOrbit p n q,shared_solves p e,?_,fun t => ⟨instant false t,shared_samples p t⟩⟩
  have k : instant false (0:ZMod n) = 0 := by simp [instant]
  rw [← k,shared_samples]

theorem common_clock :
    (∀ t x y, (n:ℂ)*mix p ((reader e).post t (joint false n q))
      ((reader e).post t (joint true n q)) x y = sharedOrbit p n q (instant false t) x y) ∧
    Solves (sharedOrbit p n q) ∧
    (∀ t j, (reader e).outcome j (sharedOrbit p n q (instant false t)) = (commonLaw t j:ℂ)) ∧
    (∀ t, commonLaw t (t-1) < commonLaw t (t:ZMod n)) := by
  refine ⟨fun t x y => ?_,shared_solves p e,fun t j => ?_,fun t => ?_⟩
  · rw [shared_samples,decoded_states]
  · rw [shared_samples,shared_read]
  have d := congrArg Complex.re (phase_cost false (n:=n))
  simp only [Complex.sub_re,Complex.conj_re,Complex.ofReal_re,Complex.re_ofNat] at d
  rw [commonLaw,commonLaw,sub_sub_cancel,sub_self,phase_zero,Complex.one_re]
  exact div_lt_div_of_pos_right (by linarith [base_pos (n:=n)])
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

end ClockNetwork.Resonance
