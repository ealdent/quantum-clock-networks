import SplitCloudScale

/-! # Ordered products in two representations with the same contractions -/
noncomputable section
namespace ADM.Split.Cloud
open SplitWick
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

/-- A uniform upper bound on the number of matching terms encountered
while merging k words of total length at most N. -/
def cost (N k : ℕ) : ℝ := (((N:ℝ) + 1)^N)^k

theorem cost_pos (N k : ℕ) : 0 < cost N k := by unfold cost; positivity

theorem cost_mono (N : ℕ) {m k : ℕ} (h : m ≤ k) : cost N m ≤ cost N k :=
  pow_le_pow_right₀ (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) h

variable {ι A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

private theorem contract_compare (L : A →ₗ[ℂ] ℂ) (R : B →ₗ[ℂ] ℂ) (d : ι → ℂ)
    (hd : ∀ b, ‖d b‖ ≤ 1) (U : List ι → A) (V : List ι → B) (l : List ι)
    (D : ℝ) (h : ∀ b r, (b,r) ∈ cuts l → ‖L (U r) - R (V r)‖ ≤ D) :
    ‖L (contract d U l) - R (contract d V l)‖ ≤ l.length * D := by
  induction l generalizing U V with
  | nil => simp
  | cons a l ih =>
    rw [contract_cons,contract_cons,map_add,map_add,←sub_add_sub_comm,map_smul,map_smul,
      ←smul_sub,smul_eq_mul,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ D]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih _ _ ?_))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hd a)).trans (h a l (by simp [cuts]))
    intro b r hr
    exact h b (a::r) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(b,r),hr,rfl⟩))

private theorem expand_compare (F : Family ι A) (G : Family ι B)
    (L : A →ₗ[ℂ] ℂ) (R : B →ₗ[ℂ] ℂ) (C : ι → ι → ℂ) (hC : ∀ a b, ‖C a b‖ ≤ 1)
    (N : ℕ) (D : ℝ) (hD : 0 ≤ D) (P : ι → Prop) (l p m : List ι)
    (ht : l.length + p.length + m.length ≤ N)
    (hl : ∀ a ∈ l, P a) (hp : ∀ a ∈ p, P a) (hm : ∀ a ∈ m, P a)
    (h : ∀ w : List ι, w.length ≤ l.length + p.length + m.length → (∀ a ∈ w, P a) →
      ‖L (F.W w) - R (G.W w)‖ ≤ D) :
    ‖L (F.expand C l p m) - R (G.expand C l p m)‖ ≤ ((N:ℝ)+1)^l.length * D := by
  induction l generalizing p m with
  | nil =>
    rw [Family.expand,Family.expand,List.length_nil,pow_zero,one_mul]
    refine h _ (by simp) ?_
    intro a ha
    exact (List.mem_append.mp ha).elim (hp a) (hm a)
  | cons a l ih =>
    rw [Family.expand,Family.expand,map_add,map_add,←sub_add_sub_comm]
    have hL : ∀ b ∈ l, P b := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    let E := ((N:ℝ)+1)^l.length * D
    have hE : 0 ≤ E := by unfold E; positivity
    have hu : ‖L (F.expand C l (a::p) m) - R (G.expand C l (a::p) m)‖ ≤ E := by
      refine ih _ _ (by simp only [List.length_cons] at *; omega) hL ?_ hm ?_
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hl _ List.mem_cons_self
        · exact hp _ hb
      intro w hw
      exact h w (by simp only [List.length_cons] at *; omega)
    have hv := contract_compare L R (C a) (hC a) (F.expand C l p) (G.expand C l p) m E
    refine (norm_add_le _ _).trans ((add_le_add hu (hv ?_)).trans ?_)
    · intro b r hr
      obtain ⟨_,hlen,hsub⟩ := cut_info hr
      refine ih p r (by simp only [List.length_cons] at *; omega) hL hp
        (fun x hx => hm _ (hsub _ hx)) ?_
      intro w hw
      exact h w (by simp only [List.length_cons] at *; omega)
    have hs : (m.length:ℝ) ≤ N := by exact_mod_cast (show m.length ≤ N by omega)
    calc
      _ ≤ E + N * E := add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hE)
      _ = _ := by rw [List.length_cons,pow_succ]; unfold E; ring

private theorem accumulate (F : Family ι A) (G : Family ι B)
    (hc : G.C = F.C) (hC : ∀ a b, ‖F.C a b‖ ≤ 1)
    (L : A →ₗ[ℂ] ℂ) (R : B →ₗ[ℂ] ℂ) (N : ℕ) (D : ℝ) (hD : 0 ≤ D) (P : ι → Prop)
    (h : ∀ w : List ι, w.length ≤ N → (∀ a ∈ w, P a) → ‖L (F.W w) - R (G.W w)‖ ≤ D)
    (l : List ι) (ls : List (List ι)) (ht : l.length + ls.flatten.length ≤ N)
    (hl : ∀ a ∈ l, P a) (hs : ∀ a ∈ ls.flatten, P a) :
    ‖L (F.W l * ordered F ls) - R (G.W l * ordered G ls)‖ ≤ cost N ls.length * D := by
  induction ls generalizing l with
  | nil =>
    simpa only [ordered_nil,mul_one,List.length_nil,cost,pow_zero,one_mul] using
      h l (by simpa using ht) hl
  | cons m ms ih =>
    simp only [List.flatten_cons,List.length_append] at ht hs
    have hm : ∀ a ∈ m, P a := fun a ha => hs a (List.mem_append_left _ ha)
    have hms : ∀ a ∈ ms.flatten, P a := fun a ha => hs a (List.mem_append_right _ ha)
    let L' := L.comp (LinearMap.mulRight ℂ (ordered F ms))
    let R' := R.comp (LinearMap.mulRight ℂ (ordered G ms))
    have hd := mul_nonneg (cost_pos N ms.length).le hD
    have he := expand_compare F G L' R' F.C hC N _ hd P l [] m
      (by simp; omega) hl (by simp) hm (fun w hw pw =>
        ih w (by simp at hw; omega) pw hms)
    rw [ordered_cons,ordered_cons,←mul_assoc,←mul_assoc,Family.product,Family.product,hc]
    refine he.trans ?_
    rw [List.length_cons,cost,cost,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by omega)) hd

/-- Comparison for arbitrary ordered products follows from comparison for one
word. The predicate restricts every free label, including after any deletions. -/
theorem ordered_compare (F : Family ι A) (G : Family ι B)
    (hc : G.C = F.C) (hC : ∀ a b, ‖F.C a b‖ ≤ 1)
    (L : A →ₗ[ℂ] ℂ) (R : B →ₗ[ℂ] ℂ) (N k : ℕ) (D : ℝ) (hD : 0 ≤ D) (P : ι → Prop)
    (h : ∀ w : List ι, w.length ≤ N → (∀ a ∈ w, P a) → ‖L (F.W w) - R (G.W w)‖ ≤ D)
    (ls : List (List ι)) (hk : ls.length ≤ k) (ht : ls.flatten.length ≤ N)
    (hs : ∀ a ∈ ls.flatten, P a) :
    ‖L (ordered F ls) - R (ordered G ls)‖ ≤ cost N k * D := by
  have he := accumulate F G hc hC L R N D hD P h [] ls (by simpa using ht) (by simp) hs
  rw [Family.W_nil,Family.W_nil,one_mul,one_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (cost_mono N hk) hD)

#print axioms cost_pos
#print axioms cost_mono
#print axioms ordered_compare
end ADM.Split.Cloud
