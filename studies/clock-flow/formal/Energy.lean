import ClockFlow.Ground
import ClockFlow.Resonance

/-! Identify the closed-edge quadratic form with the grounded inverse
from the resonance experiments. The weights of the bare mode are
irrelevant to the sign of this form. -/
noncomputable section
namespace ClockFlow.Scale
open Complex Finset
open scoped ComplexConjugate Real

variable {P : Type*} {l : List P} {b : ℝ} {K L : Matrix P P ℂ}

def pairSum (K : Matrix P P ℂ) (z : P → ℂ) (s t : List P) :=
  (s.map fun i => conj (z i) * table K z t i).sum

theorem add_column {i : P} {c : ℂ} (h : ∀ j ∈ l, K j i = c)
    (z : P → ℂ) (t : List P) :
    pairSum K z l (i::t) = conj (l.map z).sum * (c*z i) + pairSum K z l t := by
  induction l with
  | nil => simp [pairSum]
  | cons j l ih =>
    have prev := ih (fun k m => h k (List.mem_cons_of_mem _ m))
    simp only [pairSum,List.map_cons,List.sum_cons,map_add] at prev ⊢
    rw [prev]
    simp only [table,List.map_cons,List.sum_cons,h j (by simp),smul_eq_mul]
    ring

theorem oriented (d : ∀ i, K i i = 0)
    (pairs : l.Pairwise (fun i j => K i j = I*b ∧ K j i = -(I*b))) (z : P → ℂ) :
    (pairSum K z l l).re = -b * area4 (l.map z) := by
  induction l with
  | nil => simp [pairSum,area4]
  | cons i l ih =>
    obtain ⟨a,t⟩ := List.pairwise_cons.mp pairs
    have v := table_head i z (d i) a
    change (conj (z i) * table K z (i::l) i + pairSum K z l (i::l)).re = _
    rw [add_column (fun j m => (a j m).2),v,smul_eq_mul,List.map_cons,area4,
      add_re,add_re,ih t]
    simp only [mul_re,mul_im,conj_im,conj_re,I_re,I_im,ofReal_im,ofReal_re,neg_re,neg_im]
    ring

theorem dot_re (d : P → ℝ) (z : P → ℂ) (l : List P) :
    dot (l.map d) (squares (l.map z)) = (l.map fun i => d i * normSq (z i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (d i * normSq (z i) + ·) ih

variable [Fintype P]

def quadratic (L : Matrix P P ℂ) (z : P → ℂ) := (∑ i, conj (z i) * act L z i).re

theorem line_form (line : Line K (I*b) l) (z : P → ℂ) :
    quadratic K z = -b * area4 (l.map z) := by
  have h := oriented line.diag line.pairs z
  simpa only [pairSum,table,full_sum line.nodup line.covers,quadratic,act] using h

theorem offset (L : Matrix P P ℂ) [DecidableEq P] (d : P → ℝ) (t b : ℝ) (z : P → ℂ) :
    quadratic (recenter L (fun i => ↑(b*d i)) ↑(b*t)) z =
      quadratic L z - b*t * normSq (∑ i, z i) - b * ∑ i, d i * normSq (z i) := by
  have f (x : ℂ) (r : ℝ) : (conj x * (↑r*x)).re = r * normSq x := by
    simp [normSq_apply]
    ring
  have m := f (∑ i, z i) (b*t)
  rw [map_sum,Finset.sum_mul] at m
  simp only [quadratic,recenter_act,smul_eq_mul,mul_sub,sum_sub_distrib,sub_re,m]
  congr 1
  rw [re_sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [f,mul_assoc]

def close (l : List P) (z : P → ℂ) := -(l.map z).sum :: l.map z

theorem inverse_form [DecidableEq P] {d : P → ℝ} {t : ℝ}
    (line : Line (recenter L (fun i => ↑(b*d i)) ↑(b*t)) (I*b) l) (z : P → ℂ) :
    quadratic L z = b * form (t :: l.map d) (close l z) := by
  have a := line_form line z
  rw [offset] at a
  have s : area4 (close l z) = area4 (l.map z) := by
    simp [close,area4]
    ring
  rw [form,s,close]
  change _ = b * (t * normSq (-(l.map z).sum) +
    dot (l.map d) (squares (l.map z)) - _)
  rw [normSq_neg,dot_re,full_sum line.nodup line.covers,full_sum line.nodup line.covers]
  linarith

end ClockFlow.Scale
