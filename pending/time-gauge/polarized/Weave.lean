import Kernels
import Squares

/- The positive space of the theory. A state is a combination of pairs. The first part is a list of points with signs, the second a word. Overlaps are products of an overlap of lists and an overlap of words, and no combination has a negative length. -/
namespace Weave
open Swaps Ledger Mirror Squares Kernels
open scoped ComplexConjugate
open Filter Topology

/-- Points to the right of `1/2`. -/
abbrev Right := {z : ℂ // 1 / 2 < z.re}

/-- Points to the right of `-1/2`. -/
abbrev Wide := {z : ℂ // -(1 / 2) < z.re}

/-- Conjugate points. -/
def Right.bar (z : Right) : Right := ⟨conj z.1, by rw [Complex.conj_re]; exact z.2⟩

def Wide.bar (z : Wide) : Wide := ⟨conj z.1, by rw [Complex.conj_re]; exact z.2⟩

/-- What two signed points contribute. -/
noncomputable def factor (y z : Right × Bool) : ℂ := if y.2 = z.2 then (y.1.1 + z.1.1) / (y.1.1 + z.1.1 - 1) else (y.1.1 + z.1.1 - 1) / (y.1.1 + z.1.1)

/-- What a signed point contributes with a list. -/
noncomputable def along (y : Right × Bool) (w : List (Right × Bool)) : ℂ := (w.map (factor y)).prod

/-- What two lists contribute. -/
noncomputable def weave (u w : List (Right × Bool)) : ℂ := (u.map fun y => along y w).prod

theorem sum_re (y z : Right) : 1 < (y.1 + z.1).re := by
  rw [Complex.add_re]
  linarith [y.2, z.2]

theorem sum_ne (y z : Right) : y.1 + z.1 ≠ 0 := fun h => by
  have := sum_re y z
  rw [h, Complex.zero_re] at this
  linarith

theorem sum_ne' (y z : Right) : y.1 + z.1 - 1 ≠ 0 := fun h => by
  have := sum_re y z
  rw [sub_eq_zero.mp h, Complex.one_re] at this
  exact lt_irrefl _ this

/-- The sign of a point. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The exponent that approaches the contribution of two points. -/
noncomputable def expo (n : ℕ) (y z : Right × Bool) : ℂ := (sign y.2 : ℂ) * sign z.2 * part n (1 / (y.1.1 + z.1.1))

theorem factor_limit (y z : Right × Bool) : Tendsto (fun n => Complex.exp (expo n y z)) atTop (𝓝 (factor y z)) := by
  have ne := sum_ne y.1 z.1
  have ne' := sum_ne' y.1 z.1
  have small : ‖1 / (y.1.1 + z.1.1)‖ < 1 := by
    rw [norm_div, norm_one, div_lt_one (norm_pos_iff.mpr ne)]
    exact (sum_re y.1 z.1).trans_le (Complex.re_le_norm _)
  have t := part_tends small
  have e : 1 / (1 - 1 / (y.1.1 + z.1.1)) = (y.1.1 + z.1.1) / (y.1.1 + z.1.1 - 1) := by
    have : 1 - 1 / (y.1.1 + z.1.1) = (y.1.1 + z.1.1 - 1) / (y.1.1 + z.1.1) := by field_simp
    rw [this, one_div_div]
  rw [e] at t
  by_cases h : y.2 = z.2
  · have s : ∀ n, expo n y z = part n (1 / (y.1.1 + z.1.1)) := fun n => by
      rw [expo, h]
      cases z.2 <;> simp [sign]
    simpa only [s, factor, if_pos h] using t
  · have s : ∀ n, expo n y z = -part n (1 / (y.1.1 + z.1.1)) := fun n => by
      rw [expo]
      cases a : y.2 <;> cases b : z.2 <;> simp_all [sign]
    simp only [s, Complex.exp_neg, factor, if_neg h]
    simpa only [inv_div] using t.inv₀ (div_ne_zero ne ne')

theorem weave_limit (u w : List (Right × Bool)) : Tendsto (fun n => Complex.exp (pairs (expo n) u w)) atTop (𝓝 (weave u w)) := by
  have row : ∀ (y : Right × Bool) (w : List (Right × Bool)), Tendsto (fun n => Complex.exp ((w.map fun z => expo n y z).sum)) atTop (𝓝 (along y w)) := fun y w => by
    induction w with
    | nil => simp [along]
    | cons z w ih => simpa only [along, List.map_cons, List.sum_cons, List.prod_cons, Complex.exp_add] using (factor_limit y z).mul ih
  induction u with
  | nil => simp [pairs, weave]
  | cons y u ih => simpa only [pairs, weave, List.map_cons, List.sum_cons, List.prod_cons, Complex.exp_add] using (row y w).mul ih

/-- The reflection of a list. -/
def turnover (u : List (Right × Bool)) : List (Right × Bool) := u.map fun l => (l.1.bar, l.2)

/-- **The overlaps of lists are the overlaps of some vectors.** -/
theorem weave_kind : Kind fun u w => weave (turnover u) w := by
  have one : ∀ n, Kind fun y z : Right × Bool => expo n (y.1.bar, y.2) z := fun n => by
    have base : Kind fun y z : Right × Bool => 1 / (conj y.1.1 + z.1.1) := kind_inverse (f := fun y : Right × Bool => y.1.1) fun y => by linarith [y.1.2]
    have : Kind fun y z : Right × Bool => part n (1 / (conj y.1.1 + z.1.1)) := by
      refine Kind.sum _ fun k _ => ?_
      have := (base.pow (k + 1)).scale (r := 1 / (k + 1)) (by positivity)
      convert this using 3
      push_cast
      ring
    have := (kind_rank fun y : Right × Bool => (sign y.2 : ℂ)).mul this
    simpa only [Complex.conj_ofReal] using this
  refine Kind.limit (fun n => (one n).lists.exp) fun u w => ?_
  have : ∀ n, pairs (fun y z : Right × Bool => expo n (y.1.bar, y.2) z) u w = pairs (expo n) (turnover u) w := fun n => by simp [pairs, turnover, Function.comp_def]
  simpa only [this] using weave_limit (turnover u) w

/-- The overlaps of words are the overlaps of some vectors. -/
theorem word_kind : Kind fun u w : Word Wide => pair Subtype.val (word (mirror Wide.bar u)) (word w) := by
  have hc : ∀ z : Wide, (Wide.bar z).1 = conj z.1 := fun z => rfl
  have cc : ∀ z : Wide, Wide.bar (Wide.bar z) = z := fun z => Subtype.ext (Complex.conj_conj _)
  refine Kind.of (fun u w => ?_) fun ι _ x a => ?_
  · rw [← pair_bar (c := Wide.bar) hc, ← bar_word, bar_bar cc, bar_word, pair_comm]
  · have := nonneg (v := Subtype.val) (c := Wide.bar) (fun z => z.2) hc cc (∑ i, a i • word (x i))
    convert this using 2
    simp only [length, Outgrow.form, bar_sum, bar_smul, bar_word, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Labels of states: a list of signed points and a word. -/
abbrev Label := List (Right × Bool) × Word Wide

/-- The reflection of a label. -/
def reflect (l : Label) : Label := (turnover l.1, mirror Wide.bar l.2)

/-- The overlap of two labels. -/
noncomputable def overlap (l m : Label) : ℂ := weave l.1 m.1 * pair Subtype.val (word l.2) (word m.2)

/-- **The space is positive.** -/
theorem overlap_kind : Kind fun l m : Label => overlap (reflect l) m := (weave_kind.pull Prod.fst).mul (word_kind.pull Prod.snd)

#print axioms sum_re
#print axioms sum_ne
#print axioms sum_ne'
#print axioms factor_limit
#print axioms weave_limit
#print axioms weave_kind
#print axioms word_kind
#print axioms overlap_kind
end Weave
