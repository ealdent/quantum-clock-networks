import Formal.ClockTravelPhase

/-!
Two normalized one-ring waves, supported on every legal position,
color and interval. The positive constant mode has energy 1. The
winding mode is an exact eigenvector with excess spacing n.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped Real ComplexConjugate
def constant (n : ℕ) := (√(Circle.multiplicity n))⁻¹
def scale (n q : ℕ) := (√((n:ℝ)*q))⁻¹

omit [NeZero n] [Fact (2 < n)] in
theorem constant_pos (n : ℕ) : 0 < constant n := inv_pos.mpr (Real.sqrt_pos.2 (multiplicity_pos n))

omit [Fact (2 < n)] in
theorem scaling : ((n:ℝ)*q)*(scale n q)^2 = 1 := by
  have d : 0 < (n:ℝ)*q := mul_pos
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
  rw [scale,inv_pow,Real.sq_sqrt d.le,mul_inv_cancel₀ d.ne']

omit [NeZero n] [Fact (2 < n)] in
theorem constant_sq (n : ℕ) : Circle.multiplicity n * (constant n)^2 = 1 := by
  rw [constant,inv_pow,Real.sq_sqrt (multiplicity_pos _).le,mul_inv_cancel₀ (multiplicity_pos _).ne']

theorem plain_unit : ∑ _ : Shape n, (constant n)^2 = 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul,size,constant_sq]

theorem plain_eq (a : Shape n) :
    action 0 (fun _ => constant n) a = 0 * constant n := by simp [action,pin]

def tone (b : Bool) (i : Wall.Index n q) := (scale n q:ℂ) * phase b i.1
def plain (_i : Wall.Index n q) := (scale n q:ℂ)
def rest (n q : ℕ) [NeZero n] [Fact (2 < n)] : Wave n q :=
  pack (pattern plain (fun _ => constant n))
def travel (b : Bool) (n q : ℕ) [NeZero n] [Fact (2 < n)] : Wave n q :=
  pack (pattern (tone b) (profile n (baseRate n)))

variable (b : Bool)

omit [Fact (2 < n)] in
theorem indexed {v : Wall.Index n q → ℂ} (p : ∀ i, Complex.normSq (v i) = (scale n q)^2) :
    weight v = 1 := by
  simp only [weight,p,sum_const,card_univ,nsmul_eq_mul,Wall.Index,Fintype.card_prod,
    ZMod.card,Nat.cast_mul,scaling]

omit [Fact (2 < n)] in
theorem tone_norm : weight (tone (n:=n) (q:=q) b) = 1 := by
  apply indexed; intro i
  rw [tone,map_mul,phase_unit,Complex.normSq_ofReal,mul_one,sq]

omit [Fact (2 < n)] in
theorem plain_norm : weight (plain (n:=n) (q:=q)) = 1 := by
  apply indexed; intro i
  rw [plain,Complex.normSq_ofReal,sq]

omit [NeZero q] in
theorem plane (i : Wall.Index n q) :
    cycle (tone b) i = baseRate n * tone b i := by
  change scale n q * phase b i.1 - scale n q * phase b (i.1-1) +
    (scale n q * phase b i.1 - scale n q * phase b (i.1+1)) = _ * (scale n q * phase b i.1)
  linear_combination (scale n q : ℂ) * oscillation b i.1

variable (e : (n:ZMod q) ≠ 0)
include e

theorem stationary : H (rest n q) = rest n q ∧ weight (rest n q) = 1 := by
  have h := eigen (plain (n:=n) (q:=q)) (fun _ => constant n) e (r:=0) (d:=0)
    (by intro i; simp [cycle,plain]) plain_eq
  simp only [Complex.ofReal_zero,add_zero,one_smul] at h
  exact ⟨h,normalized _ _ e plain_norm plain_unit⟩

theorem traveling : H (travel b n q) = (1+(spacing n:ℂ)) • travel b n q ∧
    weight (travel b n q) = 1 := excited _ e (plane b) (tone_norm b)

end ClockNetwork.Resonance
