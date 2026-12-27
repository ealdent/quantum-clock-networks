import Formal.ClockInterveneCarrier
import Formal.ClockInterveneTwin

/-! Two independent maximally entangled pairs. We label the meter
levels in reverse energy order. Zero points may be shifted freely.
Each matched local basis vector therefore has energy zero. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

abbrev Duo (I : Type) := I × I
abbrev Four (I : Type) := Duo I × Duo I

variable {I : Type}
def twin (i : I) : Duo I := (i,i)
def screen (i : I) : Four I := (twin i,twin i)
def first (h : I → ℝ) := sumLaw h h
def last (h : I → ℝ) (x : Duo I) := -first h x
def law (h : I → ℝ) := sumLaw (first h) (last h)
def required (h : I → ℝ) (i : I) := h i + h i
def inside (h : I → ℝ) (p : Duo I) := h p.1 - h p.2

theorem matched (h : I → ℝ) (i : I) : law h (screen i) = 0 := by
  simp [law,sumLaw,screen,last,first,twin]
  ring

theorem required_inj {h : I → ℝ} (e : Function.Injective h) :
    Function.Injective (required h) := by
  intro i j g
  apply e
  unfold required at g
  linarith

variable [Fintype I]
def amp (I : Type) [Fintype I] : ℂ := (Real.sqrt (Fintype.card I) : ℂ)⁻¹

theorem norm_amp : amp I * conj (amp I) = (Fintype.card I : ℂ)⁻¹ := by
  simp only [amp,map_inv₀,conj_ofReal,← mul_inv]
  congr 1
  rw [← ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),ofReal_natCast]

def wavePair (p : Duo I) : ℂ := by
  classical
  exact if p.1 = p.2 then amp I else 0

def freshSource (I : Type) [Fintype I] : Table (Four I) :=
  tensor (outer wavePair) (outer wavePair)

theorem fresh_entry (i j : I) :
    freshSource I (screen i) (screen j) =
      (Fintype.card I : ℂ)⁻¹ * (Fintype.card I : ℂ)⁻¹ := by
  simp [freshSource,tensor,withProgram,screen,twin,outer,wavePair,norm_amp]

variable [Nonempty I]

theorem card_posC : (Fintype.card I : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

theorem pair_valid : State (outer (wavePair (I := I))) := by
  classical
  apply outer_state
  rw [Fintype.sum_prod_type]
  simp [wavePair,norm_amp,ite_mul]

theorem fresh_valid : State (freshSource I) ∧ Independent (freshSource I) :=
  ⟨tensor_state pair_valid pair_valid,prepared pair_valid pair_valid⟩

theorem exact_readings :
    mass screen (freshSource I) = (Fintype.card I : ℝ)⁻¹ ∧
    bright screen (freshSource I) = 1 := by
  have a : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have r : ∀ (i j : I), (freshSource I (screen i) (screen j)).re =
      (Fintype.card I : ℝ)⁻¹ * (Fintype.card I : ℝ)⁻¹ := by
    intro i j
    rw [fresh_entry,← ofReal_natCast,← ofReal_inv,← ofReal_mul,ofReal_re]
  simp only [mass,bright,r,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ a,one_mul,mul_inv_cancel₀ a]
  trivial

theorem detects_all {M D : Type} [Fintype M] [Fintype D] {h : I → ℝ} {E : M → ℝ}
    {ρ : Table (Duo I × M)} (s : State ρ) (p : Invariant (sumLaw (first h) E) ρ)
    (V : Send M (Duo I) D)
    (q : mass screen (emit ρ V) = mass screen (freshSource I))
    (a : bright screen (emit ρ V) = bright screen (freshSource I)) :
    Fits (required h) E := by
  apply detection screen s p V
  rw [q,a,exact_readings.1,exact_readings.2,← div_eq_mul_inv]
  apply (div_lt_one (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card I : ℝ))).mpr
  exact_mod_cast Nat.sub_lt (Fintype.card_pos (α := I)) Nat.one_pos

/-- Error bars are for the two reconstructed scalars. No division by
a possibly small observed event is necessary. -/
theorem margin {M D : Type} [Fintype M] [Fintype D] {h : I → ℝ} {E : M → ℝ}
    {ρ : Table (Duo I × M)} (s : State ρ) (p : Invariant (sumLaw (first h) E) ρ)
    (V : Send M (Duo I) D) {k : ℕ} {u v : ℝ}
    (cap : ∀ t, (covers (required h) E t).card ≤ k)
    (q : mass screen (emit ρ V) ≤ mass screen (freshSource I) + u)
    (a : bright screen (freshSource I) - v ≤ bright screen (emit ρ V)) :
    1 - (k:ℝ) / Fintype.card I ≤ v + k*u := by
  rw [exact_readings.1] at q
  rw [exact_readings.2] at a
  have b := carrier_bound screen s p V (k := k) cap
  rw [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg k)]

end ClockNetwork.Intervene.Carrier
