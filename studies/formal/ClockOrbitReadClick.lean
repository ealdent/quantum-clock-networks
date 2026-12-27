import Formal.ClockCircuitReadColumn

/-!
Turn any linear amplitude into a positive rank-at-most-one
operator. Give it at most half the identity, so that any
two amplitudes can be measured together with abstention.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrbitRead
open Readout Resonance Register Offset Apparatus Grouped

open CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

abbrev Form (Z : Type) := (Z → ℂ) →ₗ[ℂ] ℂ

def vector (L : Form Z) (i : Z) := conj (L (Meter.ket i))
def size (L : Form Z) := weight (vector L)
def factor (L : Form Z) := if size L = 0 then 1 else 1 / (2 * size L)

theorem represent (L : Form Z) (v : Z → ℂ) : dot (vector L) v = L v := by
  have e : ∑ i, v i • Meter.ket i = v := by
    funext j
    simp [Finset.sum_apply,Meter.ket]
  conv => rhs; rw [← e,map_sum]
  simp only [dot,vector,starRingEnd_self_apply,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def click (L : Form Z) : Operator Z where
  toFun u := ((factor L : ℂ) * L u) • vector L
  map_add' x y := by rw [map_add,mul_add,add_smul]
  map_smul' c u := by
    rw [map_smul,smul_eq_mul,mul_left_comm,mul_smul,RingHom.id_apply]

theorem evaluate (L : Form Z) (v : Z → ℂ) :
    click L v = ((factor L : ℂ) * L v) • vector L := rfl

theorem form (L : Form Z) (u v : Z → ℂ) :
    dot u (click L v) = (factor L : ℂ) * L v * conj (L u) := by
  rw [evaluate,dot_scale_r,← dual (vector L),represent]

theorem average (L : Form Z) (u : Z → ℂ) :
    mean (click L) u = factor L * Complex.normSq (L u) := by
  rw [mean,form,mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

theorem positive (L : Form Z) : 0 < factor L := by
  have a : 0 ≤ size L := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [factor]
  split
  · exact one_pos
  next e =>
    have b : 0 < size L := lt_of_le_of_ne a (Ne.symm e)
    positivity

theorem kernel (L : Form Z) (u : Z → ℂ) : click L u = 0 ↔ L u = 0 := by
  constructor
  · intro e
    have q := average L u
    simp only [mean,e,dot,Pi.zero_apply,mul_zero,sum_const_zero,Complex.zero_re] at q
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp q.symm).resolve_left (positive L).ne')
  intro e
  rw [evaluate,e,mul_zero,zero_smul]

end ClockNetwork.OrbitRead
