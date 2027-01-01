import SplitMomentFour

/-! # Vacuum expectations of local Wick words with an isolated factor -/
noncomputable section
namespace ADM.Split.LocalFour
open SplitLimit SplitWick SplitADM Cost Finset
open Cloud (S Word ordered)
open Grid (gram)
open Wave.Cube (Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {κ : Type} [DecidableEq κ] {j d : ℕ}


private theorem vacuum (l : Word j κ) (hl : l ≠ []) : gram 1 ((S j κ).W l 1) = 0 := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a l =>
    rw [Cloud.S_W, LinearMap.smul_apply, Grid.gram_smul_right, W.system, Wave.Frame.vacuum, mul_zero]

/-- The isolated factor can occur anywhere in the ordered product. -/
theorem isolated_zero (l : Word j κ) (ls ms : List (Word j κ)) (hl : l ≠ [])
    (ha : ∀ a ∈ l, ∀ b ∈ (ls ++ ms).flatten, a.1 ≠ b.1) :
    gram 1 (ordered (S j κ) (ls ++ l :: ms) 1) = 0 := by
  let F := S j κ
  let P (b : Addr (W.index j) κ) := ∀ a ∈ l, a.1 ≠ b.1
  let L := (Cloud.test 1 1).comp (LinearMap.mulLeft ℂ (F.W l))
  have hap (m : Word j κ) (hm : ∀ b ∈ m, P b) : F.Apart l m :=
    fun a h₁ b h₂ => ⟨Grid.C_other 1 (hm b h₂ a h₁), Grid.C_other 1 (hm b h₂ a h₁).symm⟩
  have hP : ∀ b ∈ (ls ++ ms).flatten, P b := fun b hb a h₁ => ha a h₁ b hb
  have hx : F.Apart l ls.flatten := by
    rw [List.flatten_append] at hP
    exact hap _ (fun b hb => hP b (List.mem_append_left _ hb))
  have hw (m : Word j κ) (hm : ∀ b ∈ m, P b) : L (F.W m) = 0 := by
    change gram 1 ((F.W l * F.W m) 1) = 0
    rw [F.product_apart l m (hap m hm)]
    exact vacuum _ (List.append_ne_nil_of_left_ne_nil hl _)
  have hz := Cloud.ordered_compare F F rfl Cloud.contraction_bound L 0
    (ls ++ ms).flatten.length (ls ++ ms).length 0 le_rfl P
    (fun m _ hm => by rw [hw m hm, LinearMap.zero_apply, sub_zero, norm_zero])
    (ls ++ ms) le_rfl le_rfl hP
  rw [LinearMap.zero_apply, sub_zero, mul_zero, norm_le_zero_iff] at hz
  rw [Cloud.move_front F l ls ms hx]
  exact hz

theorem ordered_vac_bound (ls : List (Word j κ)) {k : ℕ} (hk : ls.length ≤ k)
    (hd : ∀ w ∈ ls, w.length ≤ d) :
    ‖gram 1 (ordered (S j κ) ls 1)‖ ≤ Cloud.cost (k*d) k := by
  have hw (m : Word j κ) : ‖gram 1 ((S j κ).W m 1)‖ ≤ 1 := by
    by_cases h : m = []
    · simp [h, Grid.gram_unit]
    rw [vacuum m h, norm_zero]
    exact zero_le_one
  have hz := Cloud.ordered_compare (S j κ) (S j κ) rfl Cloud.contraction_bound
    (Cloud.test 1 1) 0 (k*d) k 1 zero_le_one (fun _ => True)
    (fun m _ _ => by rw [LinearMap.zero_apply, sub_zero]; exact hw m)
    ls hk (Cloud.total_length hk hd) (fun _ _ => trivial)
  rw [LinearMap.zero_apply, sub_zero, mul_one] at hz
  exact hz

omit [DecidableEq κ] in
private theorem apart {x y z w : Site (W.index j)} {l m r s : Word j κ}
    (hl : localWords x l) (hm : localWords y m) (hr : localWords z r) (hs : localWords w s)
    (he : y ∉ overlaps x ∧ z ∉ overlaps x ∧ w ∉ overlaps x) :
    ∀ a ∈ l, ∀ b ∈ [m,r,s].flatten, a.1 ≠ b.1 := by
  intro a ha b hb h
  have ht : b ∈ m ∨ b ∈ r ∨ b ∈ s := by simpa using hb
  rcases ht with h' | h' | h'
  · exact he.1 (common_letter hl hm ha h' h)
  · exact he.2.1 (common_letter hl hr ha h' h)
  exact he.2.2 (common_letter hl hs ha h' h)

theorem words_isolated {x y z w : Site (W.index j)} {l m r s : Word j κ}
    (hl : l ≠ [] ∧ localWords x l) (hm : m ≠ [] ∧ localWords y m)
    (hr : r ≠ [] ∧ localWords z r) (hs : s ≠ [] ∧ localWords w s)
    (hi : Moment.Isolated x y z w) :
    gram 1 (((S j κ).W l * (S j κ).W m * (S j κ).W r * (S j κ).W s) 1) = 0 := by
  rcases hi with h | h | h | h
  · simpa [Cloud.ordered_cons, mul_assoc] using
      isolated_zero l [] [m,r,s] hl.1 (apart hl.2 hm.2 hr.2 hs.2 h)
  · simpa [Cloud.ordered_cons, mul_assoc] using
      isolated_zero m [l] [r,s] hm.1 (apart hm.2 hl.2 hr.2 hs.2 h)
  · simpa [Cloud.ordered_cons, mul_assoc] using
      isolated_zero r [l,m] [s] hr.1 (apart hr.2 hl.2 hm.2 hs.2 h)
  simpa [Cloud.ordered_cons, mul_assoc] using
    isolated_zero s [l,m,r] [] hs.1 (apart hs.2 hl.2 hm.2 hr.2 h)

#print axioms isolated_zero
#print axioms ordered_vac_bound
#print axioms words_isolated

end ADM.Split.LocalFour
