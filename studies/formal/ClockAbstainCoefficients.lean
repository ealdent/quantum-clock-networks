import Formal.ClockAbstainLaw

/-!
On each saturated equal-energy pair use the two reciprocal
vectors. Their common normalization is one over twice
one plus the absolute cosine. Ignore every other pair.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

def Enabled (H : Z → ℝ) (ρ : Mat Z) (x : Z × Z) :=
  H x.1 = H x.2 ∧ strength ρ x = population ρ x

def amount (H F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (x : Z × Z) :=
  if Enabled H ρ x then scale (wave F s x) else 0

def entry (H F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (f : Bool) (x : Z × Z) :=
  -(amount H F ρ s x:ℂ) * step F s f x

def test (H F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (f : Bool) :=
  paired (amount H F ρ s) (entry H F ρ s f)

open scoped ComplexOrder in
theorem permutes (h : State ρ) (H F : Z → ℝ) (s : ℝ) (x : Z × Z) :
    amount H F ρ s x.swap = amount H F ρ s x := by
  have p : ρ x.2 x.1 = conj (ρ x.1 x.2) :=
    (h.positive.isHermitian.apply x.2 x.1).symm
  have e : Enabled H ρ x.swap ↔ Enabled H ρ x := by
    simp only [Enabled,strength,population,Prod.fst_swap,Prod.snd_swap,p,Complex.norm_conj,
      eq_comm (a:=H x.2),mul_comm (pop ρ x.2)]
  have r : wave F s x.swap = conj (wave F s x) := swapped F s true x
  simp only [amount,e,scale,r,Complex.conj_re]

theorem symmetric (h : State ρ) (H F : Z → ℝ) (s : ℝ) (f : Bool) (x : Z × Z) :
    conj (entry H F ρ s f x.swap) = entry H F ρ s f x := by
  simp only [entry,permutes h,swapped,map_mul,map_neg,Complex.conj_ofReal,
    starRingEnd_self_apply]

omit [Fintype Z] in
theorem range (H F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (x : Z × Z) :
    0 ≤ amount H F ρ s x ∧
    2*amount H F ρ s x * (1 + |(wave F s x).re|) ≤ 1 := by
  rw [amount]
  split_ifs
  · rw [scale]
    constructor
    · positivity
    apply le_of_eq;field_simp
  simp

omit [Fintype Z] in
theorem modulus (H F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (f : Bool) (x : Z × Z) :
    ‖entry H F ρ s f x‖ = amount H F ρ s x := by
  rw [entry,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (range H F ρ s x).1,unit,mul_one]

omit [Fintype Z] in
theorem together (H F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (x : Z × Z) :
    ‖entry H F ρ s true x + entry H F ρ s false x‖ =
      2*amount H F ρ s x * |(wave F s x).re| := by
  let u := wave F s x
  have e : u + conj u = ((2*u.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [entry,entry,← mul_add]
  change ‖-(amount H F ρ s x:ℂ) * (u + conj u)‖ = _
  rw [e,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (range H F ρ s x).1,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold u;ring

end ClockNetwork.Abstain
