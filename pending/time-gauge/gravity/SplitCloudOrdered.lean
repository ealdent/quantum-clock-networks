import SplitCloudCompare
import SplitCloudWord

/-! # Ordered products with a spatially isolated Wick factor -/
noncomputable section
namespace ADM.Split.Cloud
open SplitLimit SplitWick Grid
open Wave.Cube (Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {ι A : Type} [Ring A] [Algebra ℂ A]

theorem total_length {k d : ℕ} {ls : List (List ι)} (hk : ls.length ≤ k)
    (hd : ∀ w ∈ ls, w.length ≤ d) : ls.flatten.length ≤ k * d := by
  induction ls generalizing k with
  | nil => simp
  | cons l ls ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [List.flatten_cons,List.length_append,Nat.succ_mul,add_comm]
      exact Nat.add_le_add
        (ih (Nat.le_of_succ_le_succ hk) fun w hw => hd w (List.mem_cons_of_mem _ hw))
        (hd _ List.mem_cons_self)

/-- An isolated word can be moved to the left without reordering the other words. -/
theorem move_front (F : Family ι A) (l : List ι) (ls ms : List (List ι))
    (h : F.Apart l ls.flatten) :
    ordered F (ls ++ l :: ms) = F.W l * ordered F (ls ++ ms) := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    rw [List.flatten_cons] at h
    have hc : F.W p * F.W l = F.W l * F.W p := by
      apply F.commutes
      intro a ha b hb
      obtain ⟨h₁,h₂⟩ := h b hb a (List.mem_append_left _ ha)
      exact h₂.trans h₁.symm
    rw [List.cons_append,ordered_cons,ih (fun a ha b hb => h a ha b (List.mem_append_right _ hb)),
      ←mul_assoc,hc,mul_assoc,List.cons_append,ordered_cons]

variable {α κ : Type}

def test (u v : Poly α κ) : Op α κ →ₗ[ℂ] ℂ where
  toFun U := gram u (U v)
  map_add' U V := by rw [LinearMap.add_apply,gram_add_right]
  map_smul' c U := by rw [LinearMap.smul_apply,gram_smul_right]; rfl

theorem test_apply (u v : Poly α κ) (U : Op α κ) : test u v U = gram u (U v) := rfl

variable [DecidableEq κ]

theorem contraction_bound [DecidableEq α] (a b : Label α κ) : ‖Grid.C 1 a b‖ ≤ 1 := by
  rcases a with ⟨x,i,_|_⟩ <;> rcases b with ⟨y,k,_|_⟩ <;>
    by_cases e : x = y ∧ i = k <;> simp [Grid.C,e]

/-- At most k other words, each of length at most d. Every slot of the isolated
word survives every contraction, so all its inverse site factors remain. -/
theorem isolated_bound (u v : Poly Frequency κ) (k d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (l : Word j κ) (ls ms : List (Word j κ)),
      l.length ≤ d → (ls ++ ms).length ≤ k → (∀ w ∈ ls ++ ms, w.length ≤ d) →
      (∀ a ∈ l, ∀ b ∈ (ls ++ ms).flatten, a.1 ≠ b.1) →
      ‖gram u (ordered (S j κ) (ls ++ l :: ms) v)‖ ≤ C * (t j)⁻¹ ^ l.length := by
  obtain ⟨C,hC,h⟩ := word_bound u v (d + k*d)
  refine ⟨cost (k*d) k * C,mul_pos (cost_pos _ _) hC,fun j l ls ms hl hk hd ha => ?_⟩
  let F := S j κ
  let P (b : Addr (W.index j) κ) := ∀ a ∈ l, a.1 ≠ b.1
  let L := (test u v).comp (LinearMap.mulLeft ℂ (F.W l))
  have hap (m : Word j κ) (hm : ∀ b ∈ m, P b) : F.Apart l m :=
    fun a h₁ b h₂ => ⟨C_other 1 (hm b h₂ a h₁),C_other 1 (hm b h₂ a h₁).symm⟩
  have hP : ∀ b ∈ (ls ++ ms).flatten, P b := fun b hb a h₁ => ha a h₁ b hb
  have hx : F.Apart l ls.flatten := by
    rw [List.flatten_append] at hP
    exact hap _ (fun b hb => hP b (List.mem_append_left _ hb))
  have hi := inv_nonneg.mpr (t_pos j).le
  have he := ordered_compare F F rfl contraction_bound L 0 (k*d) k _
    (mul_nonneg hC.le (pow_nonneg hi l.length)) P
  have hw (m : Word j κ) (hm : m.length ≤ k*d) (hp : ∀ b ∈ m, P b) :
      ‖L (F.W m) - (0 : Op Frequency κ →ₗ[ℂ] ℂ) (F.W m)‖ ≤ C * (t j)⁻¹ ^ l.length := by
    rw [LinearMap.zero_apply,sub_zero]
    change ‖gram u ((F.W l * F.W m) v)‖ ≤ _
    rw [F.product_apart l m (hap m hp)]
    refine (h j _ (by rw [List.length_append]; omega)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ (one_le_t j))
        (by rw [List.length_append]; omega)) hC.le
  have hz := he hw (ls ++ ms) hk (total_length hk hd) hP
  rw [LinearMap.zero_apply,sub_zero] at hz
  rw [move_front F l ls ms hx,mul_assoc]
  exact hz

/-- No separation is needed for a constant bound on the whole ordered product. -/
theorem ordered_bound (u v : Poly Frequency κ) (k d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (ls : List (Word j κ)), ls.length ≤ k →
      (∀ w ∈ ls, w.length ≤ d) → ‖gram u (ordered (S j κ) ls v)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := isolated_bound u v k d
  refine ⟨C,hC,fun j ls hk hd => ?_⟩
  simpa only [List.nil_append,ordered_cons,Family.W_nil,one_mul,List.length_nil,pow_zero,mul_one]
    using h j [] [] ls (Nat.zero_le _) hk hd (by simp)

#print axioms total_length
#print axioms move_front
#print axioms test_apply
#print axioms contraction_bound
#print axioms isolated_bound
#print axioms ordered_bound
end ADM.Split.Cloud
