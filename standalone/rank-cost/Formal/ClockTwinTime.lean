import Formal.ClockTwinEvolution

/-!
The conditional states at all actual readings lie on a single orbit
of the original second clock. The phase advance fixes a conversion
from sites to Hamiltonian time up to direction and extra revolutions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Real Filter Topology
open scoped ComplexConjugate

def step (n : ℕ) [NeZero n] [Fact (2 < n)] := 2*π/((n:ℝ)*spacing n)
def instant (b : Bool) (t : ZMod n) := if b then -(t.val*step n) else t.val*step n

theorem step_pos : 0 < step n :=
  div_pos (mul_pos (by norm_num) pi_pos) (mul_pos
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) spacing_pos)

theorem phase_step (t : ZMod n) : spacing n * (t.val * step n) = 2*π*(t.val/(n:ℝ)) := by
  have d := spacing_pos (n:=n)
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold step
  field_simp

theorem read_phase (b : Bool) (t : ZMod n) : rotation (spacing n) (instant b t) = phase b t := by
  cases b
  · rw [instant,if_neg (by decide),rotation,phase_step,exponential]
  rw [instant,if_pos rfl,← Bool.not_false,phase_conj,exponential,rotation,
    mul_neg,phase_step,← Complex.exp_conj,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_neg,mul_neg,neg_mul]

theorem full_turn : rotation (spacing n) ((n:ℝ) * step n) = 1 := by
  have d := spacing_pos (n:=n)
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have a : spacing n*((n:ℝ)*step n) = 2*π := by unfold step; field_simp
  rw [rotation,a,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]

theorem rotation_add (r t u : ℝ) :
    rotation r (t+u) = rotation r t * rotation r u := by
  unfold rotation; rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

omit [NeZero q] in
theorem periodic (b : Bool) (τ : ℝ) :
    orbit b n q (τ+n*step n) = orbit b n q τ := by
  rw [orbit,orbit,phaseAt,phaseAt,rotation_add,full_turn,mul_one]

omit [NeZero q] in
theorem sampling (b : Bool) (t : ZMod n) : orbit b n q (instant b t) = conditioned b q t := by
  rw [orbit,conditioned,phaseAt,read_phase]; rfl

theorem autonomous (b : Bool) (e : (n:ZMod q) ≠ 0) :
    (∀ τ x y, HasDerivAt (fun s => orbit b n q s x y)
      (-Complex.I * bracket (orbit b n q τ) x y) τ) ∧
    (∀ t x y, (n:ℂ) * block t (joint b n q) x y = orbit b n q (instant b t) x y) ∧
    (∀ t, ∑ j, sample t j (joint b n q) = 1/(n:ℝ)) ∧
    (∀ t j, test j (orbit b n q (instant b t)) = (law b t j:ℂ)) := by
  refine ⟨evolution b e,fun t x y => ?_,fun t => first_prob t b e,fun t j => ?_⟩
  · rw [sampling,coherence t b e]
  rw [sampling,prediction t j b e]

theorem step_limit {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
    (growth : Tendsto N atTop atTop) :
    Tendsto (fun k => step (N k)/(N k:ℝ)^3) atTop (𝓝 (1/(4*π))) := by
  have d := pi_pos
  have h := (tendsto_const_nhds (x:=2*π)).div (spacing_limit growth) (by positivity)
  rw [show 2*π/(8*π^2) = 1/(4*π) by field_simp; norm_num] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp only [Pi.div_apply,step]
  ring

end ClockNetwork.Resonance
