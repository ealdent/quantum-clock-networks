import Strike
import Glide

/- **Waves that turn.** A wave whose direction of stretching turns with time in a fixed sense is described by the two complex directions `u = (1, i)/√2` and `ū = (1, -i)/√2`. In these directions the exchange rule becomes short. A row of such waves at equal distances is changed by the four operators that take a wave away in a way that can be written down exactly. -/
namespace Circular
open Swaps Mirror Weave Entries Reorder Relations Strike

section parts
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The entry in the directions `u` and `u`. -/
noncomputable def uu (F : Bool → Bool → E) : E := (1 / 2 : ℂ) • F false false - (1 / 2 : ℂ) • F true true + (Complex.I / 2) • F false true + (Complex.I / 2) • F true false

/-- The entry in the directions `u` and `ū`. -/
noncomputable def ub (F : Bool → Bool → E) : E := (1 / 2 : ℂ) • F false false + (1 / 2 : ℂ) • F true true - (Complex.I / 2) • F false true + (Complex.I / 2) • F true false

/-- The entry in the directions `ū` and `u`. -/
noncomputable def bu (F : Bool → Bool → E) : E := (1 / 2 : ℂ) • F false false + (1 / 2 : ℂ) • F true true + (Complex.I / 2) • F false true - (Complex.I / 2) • F true false

/-- The entry in the directions `ū` and `ū`. -/
noncomputable def bb (F : Bool → Bool → E) : E := (1 / 2 : ℂ) • F false false - (1 / 2 : ℂ) • F true true - (Complex.I / 2) • F false true - (Complex.I / 2) • F true false

/-- The four entries in the old directions, from those in the new ones. -/
theorem back_parts (F : Bool → Bool → E) (a b : Bool) : F a b = match a, b with
    | false, false => (1 / 2 : ℂ) • (uu F + bb F + ub F + bu F)
    | true, true => (1 / 2 : ℂ) • (ub F + bu F - uu F - bb F)
    | false, true => (Complex.I / 2) • (bb F + ub F - uu F - bu F)
    | true, false => (Complex.I / 2) • (bb F + bu F - uu F - ub F) := by
  cases a <;> cases b <;> simp only [uu, ub, bu, bb] <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

end parts

section rule
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {lo up : Bool → Bool → M →ₗ[ℂ] M} {s : ℂ}

/-- The exchange rule for one operator that takes a wave away and one that makes a wave. -/
def Rule (lo up : Bool → Bool → M →ₗ[ℂ] M) (s : ℂ) : Prop := ∀ a b c d q, lo a b (up c d q) = (s ^ 2 - 1)⁻¹ • ((s * (s - 1)) • up c d (lo a b q) + s • up a d (lo c b q)
    + if b = d then ∑ m, ((s - 1) • up c m (lo a m q) + up a m (lo c m q)) else 0)

/-- An operator with two directions, applied to a state. -/
abbrev on (T : Bool → Bool → M →ₗ[ℂ] M) (q : M) : Bool → Bool → M := fun a b => T a b q

theorem rule_uu (h : Rule lo up s) (n : s ^ 2 - 1 ≠ 0) (q : M) : uu (on lo (uu (on up q))) = (s ^ 2 / (s ^ 2 - 1)) • uu (on up (uu (on lo q))) := by
  simp only [uu, on, map_add, map_sub, map_smul, h _ _ _ _ q, Fintype.sum_bool, if_true, if_false, reduceCtorEq]
  match_scalars <;> field_simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem rule_ub (h : Rule lo up s) (n : s ^ 2 - 1 ≠ 0) (q : M) : ub (on lo (uu (on up q))) = (s * (s + 1) / (s ^ 2 - 1)) • uu (on up (ub (on lo q))) + (s / (s ^ 2 - 1)) • ub (on up (uu (on lo q))) := by
  simp only [uu, ub, on, map_add, map_sub, map_smul, h _ _ _ _ q, Fintype.sum_bool, if_true, if_false, reduceCtorEq]
  match_scalars <;> field_simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem rule_bu (h : Rule lo up s) (n : s ^ 2 - 1 ≠ 0) (q : M) : bu (on lo (uu (on up q))) = (s * (s - 1) / (s ^ 2 - 1)) • uu (on up (bu (on lo q))) + (s / (s ^ 2 - 1)) • bu (on up (uu (on lo q))) := by
  simp only [uu, bu, on, map_add, map_sub, map_smul, h _ _ _ _ q, Fintype.sum_bool, if_true, if_false, reduceCtorEq]
  match_scalars <;> field_simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem rule_bb (h : Rule lo up s) (n : s ^ 2 - 1 ≠ 0) (q : M) : bb (on lo (uu (on up q))) = uu (on up (bb (on lo q))) + ((s + 1) / (s ^ 2 - 1)) • bu (on up (ub (on lo q)))
    + ((s - 1) / (s ^ 2 - 1)) • ub (on up (bu (on lo q))) + (1 / (s ^ 2 - 1)) • bb (on up (uu (on lo q))) := by
  simp only [uu, bu, ub, bb, on, map_add, map_sub, map_smul, h _ _ _ _ q, Fintype.sum_bool, if_true, if_false, reduceCtorEq]
  match_scalars <;> field_simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- A wave of the mixed kind, seen by the operator that belongs to it. -/
theorem rule_mixed (h : Rule lo up s) (n : s ^ 2 - 1 ≠ 0) (q : M) : bu (on lo (ub (on up q))) = ub (on up (bu (on lo q))) + ((s + 1) / (s ^ 2 - 1)) • bb (on up (uu (on lo q)))
    + ((s - 1) / (s ^ 2 - 1)) • uu (on up (bb (on lo q))) + (1 / (s ^ 2 - 1)) • bu (on up (ub (on lo q))) := by
  simp only [uu, bu, ub, bb, on, map_add, map_sub, map_smul, h _ _ _ _ q, Fintype.sum_bool, if_true, if_false, reduceCtorEq]
  match_scalars <;> field_simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem uu_smul (k : ℂ) (T : Bool → Bool → M →ₗ[ℂ] M) (q : M) : uu (on T (k • q)) = k • uu (on T q) := by
  simp only [uu, on, map_smul]; module

theorem ub_smul (k : ℂ) (T : Bool → Bool → M →ₗ[ℂ] M) (q : M) : ub (on T (k • q)) = k • ub (on T q) := by
  simp only [ub, on, map_smul]; module

theorem bu_smul (k : ℂ) (T : Bool → Bool → M →ₗ[ℂ] M) (q : M) : bu (on T (k • q)) = k • bu (on T q) := by
  simp only [bu, on, map_smul]; module

theorem uu_zero (T : Bool → Bool → M →ₗ[ℂ] M) : uu (on T (0 : M)) = 0 := by simp [uu, on]
theorem ub_zero (T : Bool → Bool → M →ₗ[ℂ] M) : ub (on T (0 : M)) = 0 := by simp [ub, on]
theorem bu_zero (T : Bool → Bool → M →ₗ[ℂ] M) : bu (on T (0 : M)) = 0 := by simp [bu, on]
theorem bb_zero (T : Bool → Bool → M →ₗ[ℂ] M) : bb (on T (0 : M)) = 0 := by simp [bb, on]

/-- What the four operators that take a wave away do to a state `q`, with a second state `v`. -/
structure Known (lo : Bool → Bool → M →ₗ[ℂ] M) (q v : M) (g l k : ℂ) : Prop where
  none : uu (on lo q) = 0
  more : ub (on lo q) = g • q
  less : bu (on lo q) = l • q
  turn : bb (on lo q) = k • v

/-- **One more wave.** If the two ways to add a wave of the mixed kind are linked by `link`, the four operators act on the longer row in the same way. -/
theorem Known.next {q v : M} {g l k n : ℂ} (K : Known lo q v g l k) (h : Rule lo up s) (n1 : s - 1 ≠ 0) (n2 : s + 1 ≠ 0)
    (link : bu (on up q) = (n + 1) • ub (on up q) - n • uu (on up v)) (hk : k * (s - 1) = n * g) (hl : l * (s - 1) = g * (s - n - 1)) :
    Known lo (uu (on up q)) (ub (on up q)) (s / (s - 1) * g) (s / (s + 1) * l) ((n + 2) * (s / (s - 1) * g) / (s + 1)) := by
  have e : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
  have n0 : s ^ 2 - 1 ≠ 0 := by rw [e]; exact mul_ne_zero n1 n2
  have hk' : k = n * g / (s - 1) := by rw [eq_div_iff n1, hk]
  have hl' : l = g * (s - n - 1) / (s - 1) := by rw [eq_div_iff n1, hl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rule_uu h n0, K.none, uu_zero, smul_zero]
  · rw [rule_ub h n0, K.none, ub_zero, smul_zero, add_zero, K.more, uu_smul, smul_smul, e]
    congr 1
    field_simp
  · rw [rule_bu h n0, K.none, bu_zero, smul_zero, add_zero, K.less, uu_smul, smul_smul, e]
    congr 1
    field_simp
  · rw [rule_bb h n0, K.none, bb_zero, smul_zero, add_zero, K.turn, K.more, K.less, uu_smul, bu_smul, ub_smul, link, hk', hl', e]
    match_scalars <;> field_simp <;> ring

end rule

#print axioms back_parts
#print axioms rule_uu
#print axioms rule_ub
#print axioms rule_bu
#print axioms rule_bb
#print axioms rule_mixed
#print axioms uu_smul
#print axioms ub_smul
#print axioms bu_smul
#print axioms uu_zero
#print axioms ub_zero
#print axioms bu_zero
#print axioms bb_zero
#print axioms Known.next
end Circular
