import LapseOneProbe

/-! # Positive contact prevents fast concentration almost surely -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

def scale (j n : ℕ) := (n+1)^j

/-- A sequence of possibly different bounded insertions, all tested on
one state of one normal. c orients the contact to be nonnegative. -/
structure Family (s : Study R (Torus.State μ F)) (l : R) (p : ℕ → R)
    (a d : ℕ → Ω → ℝ) (c : ℝ) : Prop where
  var : ∀ n, Variable (a n)
  charge : ∀ n, Integrable (d n) μ
  sign : ∀ n z, 0 ≤ c * d n z
  form : ∀ n, Nonempty (Form s l (p n) (a n) (d n))

def Growth {G : Type} [Norm G] (v : ℕ → G) (m : ℕ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖v n‖ ≤ B * ((n:ℝ)+1)^m

variable {P : ℕ → R} {A D : ℕ → Ω → ℝ} {m : ℕ}

def scored (A D : ℕ → Ω → ℝ) (c : ℝ) (m n : ℕ) :=
  probe (A n) (D n) c (scale (m+2) n)

theorem Family.tails (h : Family s l P A D c)
    (hv : Growth (fun n => s.velocity l (P n)) m) :
    ∀ᵐ z ∂μ, Summable fun n => scored A D c m n z := by
  obtain ⟨B,hB,hv⟩ := hv
  have hp (n z) : 0 ≤ scored A D c m n z := probe_nonneg (h.var n) (h.sign n) _ _
  refine summable_ae hp (fun n => probe_int (h.var n) (h.charge n) _ _) ?_
  have hs : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    have he : Summable (fun n : ℕ => 1/(n:ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr he
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (hp n)) (fun n => ?_)
    (hs.mul_left (4 * |c| * B * ‖s.ψ.val‖))
  obtain ⟨o⟩ := h.form n
  have hh := (o.bound (h.var n) (h.charge n) c (scale (m+2) n)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv n)
      (by positivity : 0 ≤ 4 * |c|)) (norm_nonneg _))
  have he : (scale (m+2) n:ℝ) = ((n:ℝ)+1)^m * ((n:ℝ)+1)^2 := by
    simp only [scale,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    rw [pow_add]
  rw [he] at hh
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)+1)^m * ((n:ℝ)+1)^2 by positivity)
  exact hh.trans_eq (by field_simp)
#print axioms Family.tails

end ADM.LapseShell.One
