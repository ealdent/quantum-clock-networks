import Formal.ClockLotListWeights

/-!
Linear consequences of any of the positive integer certificates, including arbitrary changes of the overall spacing scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotList
open Readout Resonance Register Offset Apparatus Grouped

open SevenSteps (family population radius valid value gap steps listed short rate)
open PortPoly (skew)
open LotFrame (Physical Reads)
open LagMoment (Terms)
open scoped Real
variable {a e m n k : ℕ} {δ : ℝ} {T : Set ℝ} {f g : ℝ → ℝ → ℝ}
variable {W : Fin 4 → Fin m → ℕ}

def row (W : Fin 4 → Fin m → ℕ) (δ : ℝ) (f : ℝ → ℝ → ℝ) (i : Fin 4) :=
  ∑ j : Fin m, (W i j:ℝ) * f (population i) (δ * 2^j.val)

theorem eval (c δ : ℝ) (a e : ℕ) (i : Fin 4) :
    row W δ (LagMoment.term c a e) i = c * (δ^e / 100^a) * (moment W a e i:ℝ) := by
  simp only [row,moment,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,Nat.cast_ofNat,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [LagMoment.term,SevenSteps.rate,div_pow,mul_pow]
  ring

theorem linear (δ : ℝ) (f g : ℝ → ℝ → ℝ) (i : Fin 4) :
    row W δ (fun p u => f p u + g p u) i = row W δ f i + row W δ g i := by
  simp only [row,mul_add,sum_add_distrib]

theorem balance (d : Certificate W k) (δ : ℝ) (w : Terms n f) (b : n ≤ 2*k+1) :
    row W δ f 0 + row W δ f 2 = row W δ f 1 + row W δ f 3 := by
  induction w with
  | @one c a e z h q r =>
    simp only [eval,← mul_add,← Nat.cast_add,d.2 a e h q (by omega)]
  | add _ _ r s =>
    rw [linear,linear,linear,linear]
    linarith only [r b,s b]

theorem bound (d : Certificate W k) (y : 0 < m) (l : m ≤ 7)
    (u : δ ∈ Set.Ioc (0:ℝ) (1/64))
    (r : Reads family (first m l δ) n) : 2*k+5 ≤ n := by
  haveI := NeZero.of_pos y
  have v : first m l δ ⊆ Set.Ioo (0:ℝ) π := by
    rintro _ ⟨j,rfl⟩
    exact (SevenSteps.range u _).1
  obtain ⟨_,f,w,o⟩ := LotFrame.necessary valid ⟨_,(listed 0).1⟩ v
    ⟨_,Set.mem_range_self 0⟩ r
  by_contra! z
  have q (i : Fin 4) : 0 < skew (population i) * row W δ f i := by
    rw [row,mul_sum]
    refine sum_pos (fun j _ => ?_) univ_nonempty
    rw [mul_left_comm]
    have g := o _ (listed i).1 _ (Set.mem_range_self j)
    rw [(SevenSteps.range u (j.castLE l)).2] at g
    exact mul_pos (by exact_mod_cast d.1 i j) (by simpa [SevenSteps.value] using g)
  have eq := balance d δ w (by omega)
  have a := q 0
  have b := q 1
  have c := q 2
  have e := q 3
  rw [show population 2 = 3/10 from rfl] at c
  rw [show population 3 = 3/5 from rfl] at e
  norm_num [SevenSteps.population,PortPoly.skew,PortPoly.overlap] at a b c e
  linarith

end ClockNetwork.LotList
