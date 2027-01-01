import SplitMomentCell

/-! # Gathering every isolated word into a single uncontracted factor -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM Cost
open Wave.Cube (Frequency side)
open Grid (gram)
open Cloud (S t Word ordered)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

variable {ι A : Type} [Ring A] [Algebra ℂ A] {k : ℕ}

private def pieces (z : Bool) (b : Fin k → Bool) (u : Fin k → List ι) : List (List ι) :=
  List.ofFn fun i => if b i = z then u i else []

private theorem piece_mem {z : Bool} {b : Fin k → Bool} {u : Fin k → List ι} {a : ι}
    (h : a ∈ (pieces z b u).flatten) : ∃ i, b i = z ∧ a ∈ u i := by
  obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  split at ha
  · exact ⟨i,by assumption,ha⟩
  simp at ha

private theorem pieces_length (b : Fin k → Bool) (u : Fin k → List ι)
    (z : Bool) {d : ℕ} (h : ∀ i, (u i).length ≤ d) :
    (pieces z b u).flatten.length ≤ k*d := by
  apply Cloud.total_length (by rw [pieces,List.length_ofFn])
  intro l hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  split
  · exact h i
  exact Nat.zero_le _

private theorem pieces_power (b : Fin k → Bool) (u : Fin k → List ι) (r : ℝ) :
    r^(pieces true b u).flatten.length = ∏ i, if b i then r^(u i).length else 1 := by
  rw [pieces,List.length_flatten,List.map_ofFn,List.sum_ofFn,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply]
  split <;> simp

private theorem gather (F : Family ι A) (b : Fin k → Bool) (u : Fin k → List ι)
    (h : ∀ i, b i = true → ∀ m, m ≠ i → F.Apart (u i) (u m)) :
    (List.ofFn fun i => F.W (u i)).prod =
      F.W (pieces true b u).flatten * ordered F (pieces false b u) := by
  induction k with
  | zero => simp [pieces]
  | succ k ih =>
    let v (i : Fin k) := u i.succ
    let c (i : Fin k) := b i.succ
    have hs := ih c v (fun i hi m hm => h _ hi _ ((Fin.succ_injective k).ne hm))
    let l := (pieces true c v).flatten
    have ha : F.Apart (u 0) l := by
      intro a ha d hd
      obtain ⟨i,hi,hd'⟩ := piece_mem hd
      exact (h i.succ hi 0 (Fin.succ_ne_zero i).symm).symm a ha d hd'
    rw [List.ofFn_succ,List.prod_cons,hs,←mul_assoc,F.product_apart _ _ ha]
    cases he : b 0 with
    | true =>
      simp only [pieces,List.ofFn_succ,he,if_true,Bool.true_eq_false,if_false,
        List.flatten_cons,Cloud.ordered_cons,Family.W_nil,one_mul]
      rfl
    | false =>
      rw [F.W_perm (List.perm_append_comm (l₁:=u 0) (l₂:=l)),
        ←F.product_apart _ _ ha.symm,mul_assoc]
      simp only [pieces,List.ofFn_succ,he,if_true,Bool.false_eq_true,if_false,
        List.flatten_cons,List.nil_append,Cloud.ordered_cons]
      rfl

/-- The contribution of every marked word retains all of its free-letter
powers. The unmarked words keep their relative order and may overlap. -/
theorem marked_bound (F : Family ι A) (L : A →ₗ[ℂ] ℂ) (d : ℕ)
    (hc : ∀ a b, ‖F.C a b‖ ≤ 1) (D r : ℝ) (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hw : ∀ l : List ι, l.length ≤ k*d+k*d → ‖L (F.W l)‖ ≤ D * r^l.length)
    (b : Fin k → Bool) (u : Fin k → List ι) (hu : ∀ i, (u i).length ≤ d)
    (h : ∀ i, b i = true → ∀ m, m ≠ i → F.Apart (u i) (u m)) :
    ‖L (List.ofFn fun i => F.W (u i)).prod‖ ≤
      Cloud.cost (k*d) k * D * ∏ i, if b i then r^(u i).length else 1 := by
  let l := (pieces true b u).flatten
  let ls := pieces false b u
  let p := fun a => ∀ y ∈ l, F.C y a = 0 ∧ F.C a y = 0
  have hp : ∀ a ∈ ls.flatten, p a := by
    intro a ha y hy
    obtain ⟨i,hi,h₁⟩ := piece_mem hy
    obtain ⟨m,hm,h₂⟩ := piece_mem ha
    have hn : m ≠ i := by intro he; rw [he,hi] at hm; contradiction
    exact h i hi m hn y h₁ a h₂
  let L' := L.comp (LinearMap.mulLeft ℂ (F.W l))
  have he := Cloud.ordered_compare F F rfl hc L' 0 (k*d) k _
    (mul_nonneg hD (pow_nonneg hr l.length)) p
  have ht (w : List ι) (hl : w.length ≤ k*d) (hg : ∀ a ∈ w, p a) :
      ‖L' (F.W w) - (0 : A →ₗ[ℂ] ℂ) (F.W w)‖ ≤ D * r^l.length := by
    rw [LinearMap.zero_apply,sub_zero]
    have ha : F.Apart l w := fun a ha x hx => hg x hx a ha
    change ‖L (F.W l * F.W w)‖ ≤ _
    rw [F.product_apart _ _ ha]
    refine (hw _ (by rw [List.length_append]; exact Nat.add_le_add (pieces_length b u true hu) hl)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr hr' (by rw [List.length_append]; omega)) hD
  have hz := he ht ls (by simp [ls,pieces])
    (pieces_length b u false hu) hp
  rw [LinearMap.zero_apply,sub_zero] at hz
  rw [gather F b u h,←pieces_power,mul_assoc]
  exact hz

#print axioms marked_bound
end ADM.Split.Moment
