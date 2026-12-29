import ShiftedContact

/-! # The regular kernel is unique modulo three translated contacts

For each output point x choose a multiplier vanishing at all three
possible input points. A power kills every contact contribution when
tested at x. Its action on smooth covector fields is injective, since
each factor is the sine multiplier minus one of its putative eigenvalues.
-/
noncomputable section
namespace Wheeler.GraphContact
open TorusSpace Contact
variable {J : Type} {T : Module.End ℝ (Fields J)}
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

private def cut (x : Point) := sn 0 - algebraMap ℝ R (eval x (sn 0))

private def mask (e x : Point) := cut x * (cut (x+e) * cut (x + -e))

private theorem mask_zero (e x t : Point) (ht : Offset e t) :
    eval x (translate t (mask e x)) = 0 := by
  have z (y : Point) : eval y (cut y) = 0 := by
    rw [cut, map_sub]
    exact sub_self _
  rw [eval_translate, mask, map_mul, map_mul]
  rcases ht with h | h | h <;> rw [h]
  · rw [add_zero, z, zero_mul]
  · rw [z (x+e), zero_mul, mul_zero]
  · rw [z (x + -e), mul_zero, mul_zero]

private theorem cut_cancel (x : Point) (p : Fields J) (h : fieldMult J (cut x) p = 0) :
    p = 0 := by
  have a : fieldMult J (sn 0) p = eval x (sn 0) • p := by
    funext i
    have h' := congrFun h i
    rw [fieldMult_apply, cut, sub_mul, Pi.zero_apply] at h'
    rw [fieldMult_apply, Pi.smul_apply, Algebra.smul_def]
    exact sub_eq_zero.mp h'
  let S := Submodule.span ℝ ({p} : Set (Fields J))
  have fin : Module.Finite ℝ S := by unfold S; infer_instance
  have st : ∀ v ∈ S, fieldMult J (sn 0) v ∈ S := by
    intro v hv
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, a, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have eq := noModes_fields J S fin st
  exact (Submodule.eq_bot_iff _).mp eq p (Submodule.subset_span rfl)

private theorem mask_cancel (e x : Point) (p : Fields J) (h : fieldMult J (mask e x) p = 0) :
    p = 0 := by
  apply cut_cancel (x + -e)
  apply cut_cancel (x+e)
  apply cut_cancel x
  simpa only [mask, funext_iff, fieldMult_apply, mul_assoc] using h

private theorem kill_term (x : Point) (s a : R) (ha : eval x a = 0)
    (hl : Local (fieldMult J s) (fieldMult J a) T) :
    ∃ n : ℕ, ∀ v i, eval x (T ((fieldMult J s ^ n) v) i) = 0 := by
  obtain ⟨n,hn⟩ := hl
  use n
  induction n generalizing T with
  | zero =>
    change T = 0 at hn
    intro v i
    rw [hn, LinearMap.zero_apply, Pi.zero_apply, map_zero]
  | succ n ih =>
    intro v i
    have e := ih (T := delta (fieldMult J s) (fieldMult J a) T) hn v i
    rw [pow_succ', Module.End.mul_apply]
    simpa only [delta_apply, LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply,
      fieldMult_apply, map_sub, map_mul, ha, zero_mul, sub_zero] using e

private theorem kill_mask {e : Point} (h : GraphContact e T) (x : Point) :
    ∃ n : ℕ, ∀ v i, eval x (T ((fieldMult J (mask e x) ^ n) v) i) = 0 := by
  induction h with
  | one ht h => exact kill_term x _ _ (mask_zero _ _ _ ht) (h _)
  | smul _ c h =>
    obtain ⟨n,hn⟩ := h
    refine ⟨n,fun v i => ?_⟩
    rw [LinearMap.smul_apply, Pi.smul_apply, map_smul, hn, smul_zero]
  | add _ _ h g =>
    obtain ⟨m,hm⟩ := h
    obtain ⟨n,hn⟩ := g
    refine ⟨m+n,fun v i => ?_⟩
    have swap : (fieldMult J (mask e x) ^ m) ((fieldMult J (mask e x) ^ n) v) =
        (fieldMult J (mask e x) ^ n) ((fieldMult J (mask e x) ^ m) v) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, Nat.add_comm]
    rw [LinearMap.add_apply, Pi.add_apply, map_add, pow_add, Module.End.mul_apply,
      hm, zero_add, swap, hn]

variable [Fintype J]

private theorem test_cancel (e x : Point) (n : ℕ) (p : Fields J)
    (h : ∀ v, pairing p ((fieldMult J (mask e x) ^ n) v) = 0) : p = 0 := by
  induction n generalizing p with
  | zero => exact pairing_separates _ h
  | succ n ih =>
    apply mask_cancel e x
    apply ih
    intro v
    rw [← h v, pow_succ', Module.End.mul_apply, pairing_def, pairing_def]
    simp only [fieldMult_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg avg (by ring)

theorem regular_zero {e : Point} {K : Point → J → Fields J}
    (a : GraphContact e T) (h : Region.Represents T K) : K = 0 ∧ T = 0 := by
  have z : K = 0 := by
    funext x i
    obtain ⟨n,hn⟩ := kill_mask a x
    apply test_cancel e x n
    exact fun v => (h _ _ _).trans (hn v i)
  refine ⟨z, LinearMap.ext fun v => funext fun i => eval_ext fun x => ?_⟩
  rw [← h x i v, z]
  simp

theorem unique {e : Point} {S : Module.End ℝ (Fields J)} {K L : Point → J → Fields J}
    (a : GraphContact e (S - T)) (h : Region.Represents S K) (g : Region.Represents T L) :
    K = L ∧ S = T := by
  have r : Region.Represents (S-T) (K-L) := by
    intro x i v
    simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply, h x i v, g x i v]
  have q := a.regular_zero r
  exact ⟨sub_eq_zero.mp q.1, sub_eq_zero.mp q.2⟩

#print axioms regular_zero
#print axioms unique
end Wheeler.GraphContact

namespace Wheeler.GraphContact
open TorusSpace Contact
variable {J : Type} [Fintype J]
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

private theorem move_power (s : R) (n : ℕ) (p v : Fields J) :
    pairing ((fieldMult J s ^ n) p) v = pairing p ((fieldMult J s ^ n) v) := by
  have transfer (u w : Fields J) : pairing (fieldMult J s u) w = pairing u (fieldMult J s w) := by
    simp only [pairing_def, fieldMult_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg avg (by ring)
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [pow_succ', Module.End.mul_apply, transfer, ih]
    conv_rhs => rw [pow_succ, Module.End.mul_apply]

/-- Overlap of two different choices of inner displacement. A regular
kernel cannot hide in the union of the two sets of contact graphs. -/
theorem union_zero {e d : Point} {S T : Module.End ℝ (Fields J)} {K : Point → J → Fields J}
    (hs : GraphContact e S) (ht : GraphContact d T) (h : Region.Represents (S - T) K) :
    K = 0 := by
  funext x i
  obtain ⟨m,hm⟩ := kill_mask hs x
  obtain ⟨n,hn⟩ := kill_mask ht x
  let A := fieldMult J (mask e x)
  let B := fieldMult J (mask d x)
  have comm : Commute A B := by
    apply LinearMap.ext
    intro v
    funext j
    rw [Module.End.mul_apply, Module.End.mul_apply]
    exact mul_left_comm _ _ _
  have zero : (A ^ m) (K x i) = 0 := by
    apply test_cancel d x n
    intro v
    rw [show pairing ((A ^ m) (K x i)) ((B ^ n) v) =
      pairing (K x i) ((A ^ m) ((B ^ n) v)) from move_power _ _ _ _, h,
      LinearMap.sub_apply, Pi.sub_apply, map_sub, hm]
    have swap : (A ^ m) ((B ^ n) v) = (B ^ n) ((A ^ m) v) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, (comm.pow_pow m n).eq]
    rw [swap, hn, sub_self]
  apply test_cancel e x m
  intro v
  rw [← move_power, zero, map_zero, LinearMap.zero_apply]

#print axioms union_zero
end Wheeler.GraphContact
