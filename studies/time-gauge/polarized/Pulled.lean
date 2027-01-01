import Spin
import Firm

/- **A far wave is pulled through a word.** Operators that take waves away act near the axis on a state to which a wave far away has been added. The far wave can be brought to the front, and what this costs is small compared with one divided by the distance. The constants do not depend on the state. -/
namespace Pulled
open Swaps Mirror Weave Entries Reorder Relations Conjugate Circular Evenly Glide Words Symmetric Crossed Coherent Spin
open scoped ComplexConjugate InnerProductSpace

/-- `Mix P C v`: the state `v` is a combination of states with the property `P`, and the numbers in front add up to at most `C`. -/
inductive Mix (P : Waves → Prop) : ℝ → Waves → Prop
  | zero : Mix P 0 0
  | one {v : Waves} (k : ℂ) : P v → Mix P ‖k‖ (k • v)
  | add {C D : ℝ} {v w : Waves} : Mix P C v → Mix P D w → Mix P (C + D) (v + w)
  | le {C D : ℝ} {v : Waves} : Mix P C v → C ≤ D → Mix P D v

variable {P Q : Waves → Prop} {C D : ℝ} {v w : Waves}

theorem Mix.nonneg (h : Mix P C v) : 0 ≤ C := by
  induction h with
  | zero => exact le_rfl
  | one k _ => exact norm_nonneg k
  | add _ _ h h' => exact add_nonneg h h'
  | le _ l h => exact h.trans l

theorem Mix.norm (h : Mix P C v) {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ v, P v → ‖v‖ ≤ B) : ‖v‖ ≤ C * B := by
  induction h with
  | zero => simp
  | one k p => rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB _ p) (norm_nonneg _)
  | add _ _ h h' => rw [add_mul]; exact norm_add_le_of_le h h'
  | le _ l h => exact h.trans (mul_le_mul_of_nonneg_right l B0)

theorem Mix.term {k : ℂ} {C : ℝ} (p : P v) (h : ‖k‖ ≤ C) : Mix P C (k • v) := (Mix.one k p).le h

theorem Mix.pure (p : P v) : Mix P 1 v := by simpa using Mix.one (P := P) (1 : ℂ) p

theorem Mix.smul (h : Mix P C v) (k : ℂ) : Mix P (‖k‖ * C) (k • v) := by
  induction h with
  | zero => simpa using Mix.zero
  | one m p => rw [smul_smul, ← norm_mul]; exact Mix.one _ p
  | add _ _ h h' => rw [mul_add, smul_add]; exact h.add h'
  | le _ l h => exact h.le (mul_le_mul_of_nonneg_left l (norm_nonneg _))

theorem Mix.map (h : Mix P C v) (T : Waves →ₗ[ℂ] Waves) {K : ℝ} (hT : ∀ v, P v → Mix Q K (T v)) (K0 : 0 ≤ K) : Mix Q (K * C) (T v) := by
  induction h with
  | zero => simpa using Mix.zero
  | one m p => rw [map_smul, mul_comm]; exact (hT _ p).smul m
  | add _ _ h h' => rw [mul_add, map_add]; exact h.add h'
  | le _ l h => exact h.le (mul_le_mul_of_nonneg_left l K0)

/-- The points of a word. -/
def points (ℓ : List Letter) : List Right := ℓ.map Prod.snd

section numbers
variable {z : ℝ} {s : ℂ}

theorem far_numbers (hz : 4 ≤ z) (hs : z - 1 ≤ s.re) : ‖(s ^ 2 - 1)⁻¹‖ ≤ 4 / z ∧ ‖(s ^ 2 - 1)⁻¹ * s‖ ≤ 4 / z ∧ ‖(s ^ 2 - 1)⁻¹ * (s - 1)‖ ≤ 4 / z ∧ s ^ 2 - 1 ≠ 0 ∧ s + 1 ≠ 0 ∧ s - 1 ≠ 0 := by
  have z0 : 0 < z := by linarith
  have a1 : z / 2 ≤ ‖s - 1‖ := le_trans (by rw [Complex.sub_re, Complex.one_re]; linarith) (Complex.re_le_norm (s - 1))
  have a2 : z ≤ ‖s + 1‖ := le_trans (by rw [Complex.add_re, Complex.one_re]; linarith) (Complex.re_le_norm (s + 1))
  have a3 : ‖s‖ ≤ ‖s + 1‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    nlinarith
  have n1 : s - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have n2 : s + 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have p1 : 0 < ‖s - 1‖ := by linarith
  have p2 : 0 < ‖s + 1‖ := by linarith
  have e : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
  have b1 : ‖s - 1‖⁻¹ ≤ 2 / z := by rw [show 2 / z = (z / 2)⁻¹ by field_simp]; exact inv_anti₀ (by linarith) a1
  have b2 : ‖s + 1‖⁻¹ ≤ 1 / z := by rw [one_div]; exact inv_anti₀ z0 a2
  have b3 : 2 / z ≤ 4 / z := div_le_div_of_nonneg_right (by norm_num) z0.le
  have b4 : 1 / z ≤ 1 := by rw [div_le_one z0]; linarith
  have b5 : 1 / z ≤ 4 / z := div_le_div_of_nonneg_right (by norm_num) z0.le
  refine ⟨?_, ?_, ?_, by rw [e]; exact mul_ne_zero n1 n2, n2, n1⟩
  · rw [e, norm_inv, norm_mul, mul_inv]
    calc _ ≤ 2 / z * 1 := mul_le_mul b1 (b2.trans b4) (by positivity) (by positivity)
      _ ≤ _ := by linarith
  · rw [e, norm_mul, norm_inv, norm_mul, mul_inv, mul_assoc]
    calc _ ≤ 2 / z * 1 := mul_le_mul b1 (by rw [inv_mul_le_iff₀ p2, mul_one]; exact a3) (by positivity) (by positivity)
      _ ≤ _ := by linarith
  · rw [show (s ^ 2 - 1)⁻¹ * (s - 1) = (s + 1)⁻¹ by rw [e]; field_simp, norm_inv]
    exact b2.trans b5

end numbers

section pull
variable {z : Right} (hz : 4 ≤ z.1.re)

/-- The states that appear when the far wave has been brought to the front. -/
def Front (z : Right) (V : List Right) (q : Waves) (v : Waves) : Prop := ∃ (c d : Bool) (ℓ : List Letter), points ℓ = V ∧ v = create c d z (takes ℓ q)

/-- The states in which the operator at the far point acts first. -/
def First (z : Right) (V : List Right) (q : Waves) (v : Waves) : Prop := ∃ (c d : Bool) (ℓ : List Letter), points ℓ = V ∧ v = takes ℓ (remove c d z q)

include hz in
/-- One operator goes past the far wave. -/
theorem one_past {x : Letter} (hx : x.2.1.re = 1) (c d : Bool) (ℓ : List Letter) (q : Waves) :
    ∃ r, Mix (Front z (x.2 :: points ℓ) q) (24 / z.1.re) r ∧ remove x.1.1 x.1.2 x.2 (create c d z (takes ℓ q)) = create c d z (takes (x :: ℓ) q) + r := by
  obtain ⟨⟨a, b⟩, y⟩ := x
  have hx' : y.1.re = 1 := hx
  obtain ⟨n1, n2, n3, n0, n4, n5⟩ := far_numbers (s := y.1 + z.1) hz (by rw [Complex.add_re]; linarith)
  have fr : ∀ a' b' c' d', Front z (y :: points ℓ) q (create c' d' z (remove a' b' y (takes ℓ q))) := fun a' b' c' d' => ⟨c', d', ((a', b'), y) :: ℓ, rfl, rfl⟩
  have pos : 0 ≤ 4 / z.1.re := by have := z.2; positivity
  have side : ∀ k : ℂ, ‖k‖ ≤ 4 / z.1.re → ‖k * if b = d then (1 : ℂ) else 0‖ ≤ 4 / z.1.re := fun k hk => by
    split_ifs
    · simpa using hk
    · simpa using pos
  have m := (((Mix.term (fr a b c d) (k := -(((y.1 + z.1) ^ 2 - 1)⁻¹ * (y.1 + z.1 - 1))) (C := 4 / z.1.re) (by rw [norm_neg]; exact n3)).add (Mix.term (fr c b a d) n2)).add
    ((Mix.term (fr a false c false) (side _ n3)).add (Mix.term (fr c false a false) (side _ n1)))).add ((Mix.term (fr a true c true) (side _ n3)).add (Mix.term (fr c true a true) (side _ n1)))
  refine ⟨_, m.le (le_of_eq (by ring)), ?_⟩
  show remove a b y (create c d z (takes ℓ q)) = create c d z (remove a b y (takes ℓ q)) + _
  rw [Firm.swap]
  have k : ((y.1 + z.1) ^ 2 - 1)⁻¹ * ((y.1 + z.1) * (y.1 + z.1 - 1)) = 1 - ((y.1 + z.1) ^ 2 - 1)⁻¹ * (y.1 + z.1 - 1) := by
    rw [show (y.1 + z.1) ^ 2 - 1 = (y.1 + z.1 - 1) * (y.1 + z.1 + 1) by ring]
    field_simp
    ring
  rw [k]
  module

include hz in
/-- **The far wave is brought to the front.** -/
theorem pull_make (c d : Bool) (q : Waves) : ∀ ℓ : List Letter, (∀ x ∈ ℓ, x.2.1.re = 1) → ∃ r, Mix (Front z (points ℓ) q) (32 ^ ℓ.length / z.1.re) r ∧ takes ℓ (create c d z q) = create c d z (takes ℓ q) + r
  | [], _ => ⟨0, Mix.zero.le (by have := z.2; positivity), by simp [takes]⟩
  | x :: ℓ, h => by
    have z0 : 0 < z.1.re := by linarith
    obtain ⟨r, hr, e⟩ := pull_make c d q ℓ fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨r', hr', e'⟩ := one_past hz (h x List.mem_cons_self) c d ℓ q
    have m := hr.map (Q := Front z (x.2 :: points ℓ) q) (K := 7) (remove x.1.1 x.1.2 x.2) (fun v ⟨c', d', ℓ', p, ev⟩ => by
      obtain ⟨r'', hr'', e''⟩ := one_past hz (h x List.mem_cons_self) c' d' ℓ' q
      rw [ev, e'']
      rw [p] at hr''
      refine ((Mix.pure ⟨c', d', x :: ℓ', by rw [← p]; rfl, rfl⟩).add hr'').le ?_
      have : 24 / z.1.re ≤ 6 := by rw [div_le_iff₀ z0]; linarith
      linarith) (by norm_num)
    refine ⟨r' + remove x.1.1 x.1.2 x.2 r, (hr'.add m).le ?_, ?_⟩
    · rw [List.length_cons, pow_succ, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ z0.le
      have : (1 : ℝ) ≤ 32 ^ ℓ.length := one_le_pow₀ (by norm_num)
      linarith
    · rw [takes_cons, e, map_add, e', takes_cons]
      abel

include hz in
/-- One operator goes past the operator at the far point. -/
theorem one_swap {x : Letter} (hx : x.2.1.re = 1) (c d : Bool) (p : Waves) :
    remove c d z (remove x.1.1 x.1.2 x.2 p) = remove x.1.1 x.1.2 x.2 (remove c d z p) + (((z.1 - x.2.1) ^ 2 - 1)⁻¹ • remove x.1.1 x.1.2 x.2 (remove c d z p) + (((z.1 - x.2.1) ^ 2 - 1)⁻¹ * (z.1 - x.2.1)) • remove c x.1.2 x.2 (remove x.1.1 d z p)
      + ((-(((z.1 - x.2.1) ^ 2 - 1)⁻¹ * (z.1 - x.2.1))) • remove x.1.1 d x.2 (remove c x.1.2 z p) + (-((z.1 - x.2.1) ^ 2 - 1)⁻¹) • remove c d x.2 (remove x.1.1 x.1.2 z p))) := by
  obtain ⟨-, -, -, n0, -, -⟩ := far_numbers (s := z.1 - x.2.1) hz (by rw [Complex.sub_re, hx])
  have h : remove c d z (remove x.1.1 x.1.2 x.2 p) = _ := lower_swap (z := z) (x := x.2) rfl n0 c d x.1.1 x.1.2 p
  rw [h]
  have k : ((z.1 - x.2.1) ^ 2 - 1)⁻¹ * ((z.1 - x.2.1) * (z.1 - x.2.1)) = 1 + ((z.1 - x.2.1) ^ 2 - 1)⁻¹ := by
    field_simp
    ring
  have h' : ∀ A B C D : Waves, ((z.1 - x.2.1) ^ 2 - 1)⁻¹ • ((z.1 - x.2.1) • ((z.1 - x.2.1) • A + B) - ((z.1 - x.2.1) • C + D)) = (((z.1 - x.2.1) ^ 2 - 1)⁻¹ * ((z.1 - x.2.1) * (z.1 - x.2.1))) • A + (((z.1 - x.2.1) ^ 2 - 1)⁻¹ * (z.1 - x.2.1)) • B
      + ((-(((z.1 - x.2.1) ^ 2 - 1)⁻¹ * (z.1 - x.2.1))) • C + (-((z.1 - x.2.1) ^ 2 - 1)⁻¹) • D) := fun A B C D => by module
  refine (h' _ _ _ _).trans ?_
  rw [k, add_smul, one_smul]
  simp only [add_assoc]
  rfl

include hz in
/-- **The operator at the far point acts first.** -/
theorem pull_take (q : Waves) : ∀ ℓ : List Letter, (∀ x ∈ ℓ, x.2.1.re = 1) → ∀ c d : Bool, ∃ r, Mix (First z (points ℓ) q) (32 ^ ℓ.length / z.1.re) r ∧ remove c d z (takes ℓ q) = takes ℓ (remove c d z q) + r
  | [], _, c, d => ⟨0, Mix.zero.le (by have := z.2; positivity), by simp [takes]⟩
  | x :: ℓ, h, c, d => by
    have z0 : 0 < z.1.re := by linarith
    have hx := h x List.mem_cons_self
    have ih := pull_take q ℓ fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨n1, n2, -, -, -, -⟩ := far_numbers (s := z.1 - x.2.1) hz (by rw [Complex.sub_re, hx])
    set E := (32 : ℝ) ^ ℓ.length / z.1.re with hE
    have E1 : (32 : ℝ) ^ ℓ.length = E * z.1.re := by rw [hE]; field_simp
    have E0 : 0 ≤ E := by positivity
    -- one operator at `x` after the operator at the far point
    have one : ∀ a b c d : Bool, ∃ r, Mix (First z (points (x :: ℓ)) q) E r ∧ remove a b x.2 (remove c d z (takes ℓ q)) = takes (((a, b), x.2) :: ℓ) (remove c d z q) + r := fun a b c d => by
      obtain ⟨r, hr, e⟩ := ih c d
      refine ⟨remove a b x.2 r, ?_, by rw [e, map_add]; rfl⟩
      simpa using hr.map (Q := First z (points (x :: ℓ)) q) (K := 1) (remove a b x.2) (fun v ⟨c', d', ℓ', p, ev⟩ => Mix.pure ⟨c', d', ((a, b), x.2) :: ℓ', by rw [← show x.2 :: points ℓ = points (x :: ℓ) from rfl, ← p]; rfl, by rw [ev]; rfl⟩) zero_le_one
    have all : ∀ a b c d : Bool, Mix (First z (points (x :: ℓ)) q) (1 + E) (remove a b x.2 (remove c d z (takes ℓ q))) := fun a b c d => by
      obtain ⟨r, hr, e⟩ := one a b c d
      rw [e]
      exact (Mix.pure ⟨c, d, ((a, b), x.2) :: ℓ, rfl, rfl⟩).add hr
    obtain ⟨r, hr, e⟩ := one x.1.1 x.1.2 c d
    have n1' : ‖-((z.1 - x.2.1) ^ 2 - 1)⁻¹‖ ≤ 4 / z.1.re := by rw [norm_neg]; exact n1
    have n2' : ‖-(((z.1 - x.2.1) ^ 2 - 1)⁻¹ * (z.1 - x.2.1))‖ ≤ 4 / z.1.re := by rw [norm_neg]; exact n2
    have m := (((all x.1.1 x.1.2 c d).smul (((z.1 - x.2.1) ^ 2 - 1)⁻¹)).add ((all c x.1.2 x.1.1 d).smul (((z.1 - x.2.1) ^ 2 - 1)⁻¹ * (z.1 - x.2.1)))).add
      (((all x.1.1 d c x.1.2).smul (-(((z.1 - x.2.1) ^ 2 - 1)⁻¹ * (z.1 - x.2.1)))).add ((all c d x.1.1 x.1.2).smul (-((z.1 - x.2.1) ^ 2 - 1)⁻¹)))
    refine ⟨_, (hr.add m).le ?_, ?_⟩
    · have p : 0 ≤ 1 + E := by linarith
      have q4 : (4 / z.1.re) * z.1.re = 4 := by field_simp
      have f0 : 0 ≤ 4 / z.1.re := by positivity
      have f1 : 4 / z.1.re ≤ 1 := by rw [div_le_one z0]; exact hz
      have big : 1 / z.1.re ≤ E := by rw [hE]; exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) z0.le
      have goal : (32 : ℝ) ^ (x :: ℓ).length / z.1.re = 32 * E := by rw [List.length_cons, pow_succ, hE]; ring
      rw [goal]
      have t : ∀ k : ℝ, k ≤ 4 / z.1.re → k * (1 + E) ≤ 4 / z.1.re * (1 + E) := fun k hk => mul_le_mul_of_nonneg_right hk p
      have : 4 / z.1.re * (1 + E) ≤ 4 * E + E := by
        rw [mul_add, mul_one]
        have : 4 / z.1.re = 4 * (1 / z.1.re) := by ring
        nlinarith [mul_le_mul_of_nonneg_right f1 E0]
      linarith [t _ n1, t _ n2, t _ n1', t _ n2']
    · rw [show takes (x :: ℓ) q = remove x.1.1 x.1.2 x.2 (takes ℓ q) from rfl, one_swap hz hx c d, e]
      rw [show takes (x :: ℓ) (remove c d z q) = takes (((x.1.1, x.1.2), x.2) :: ℓ) (remove c d z q) from rfl]
      simp only [add_assoc]

end pull

#print axioms Mix.nonneg
#print axioms Mix.norm
#print axioms Mix.term
#print axioms Mix.pure
#print axioms Mix.smul
#print axioms Mix.map
#print axioms far_numbers
#print axioms one_past
#print axioms pull_make
#print axioms one_swap
#print axioms pull_take
end Pulled
