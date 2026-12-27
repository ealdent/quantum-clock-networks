import Formal.ClockResidentGuards

/-! The two local zeroes connect precisely the words with the same
visible intersection. All amplitudes off the notebook therefore
depend on that intersection alone. No source model enters. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open StillGround Finset
variable {n : ℕ} [NeZero n] {R : Type} [Fintype R]

def full : Legal n := chart (false,0)
theorem full_at (i : Fin n) : (full : Legal n).val i = true := by
  change stripe false 0 i = true
  simp [stripe]
theorem all (s : Mask n) : label (full,s) = s := by funext i; simp [label,keep,full_at]

variable {F : State n R}

omit [NeZero n] in
theorem erase (c : Checks F) (a : Legal n) (t : Mask n) :
    F (a,t) = F (a,keep a.val t) := by
  funext r
  apply invariant_outside (fun i => a.val i = false) (fun k => F (a,k) r)
  · intro j d u
    exact congrFun ((zero_gap _ _ _).mp (c.dark a u j d)).symm r
  · intro i hi
    cases e : a.val i <;> simp_all [keep]

theorem extend (h : 2 ≤ n) (c : Checks F) (s : Mask n) (k : ℕ)
    (a : Legal n) (ha : sub s a.val) (left : n - depth a.val ≤ k) :
    F (a,s) = F (full,s) := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases d : sub (full : Legal n).val a.val
    · rw [show a = full from Subtype.ext (sub_equal (fun i _ => full_at i) d)]
    obtain ⟨i,x,y,_⟩ := boundary h a.property full.property (fun j _ => full_at j) d
    have e : (toggle h a i).val = StillGround.flip i a.val := if_pos x
    have v : s i = false := by
      cases z : s i
      · rfl
      · exact absurd (ha i z) (by simp [y])
    have inc : sub s (toggle h a i).val := by
      intro j t
      rw [e]
      have ne : j ≠ i := by rintro rfl; simp [v] at t
      simpa [StillGround.flip,ne] using ha j t
    have lt : n - depth (toggle h a i).val < k := by
      have top := finite_space (toggle h a i).val
      rw [e,plus_one y] at top ⊢
      omega
    exact ((zero_gap _ _ _).mp (c.enabled a _ s i e v)).trans (ih _ lt _ inc le_rfl)

theorem factor (h : 2 ≤ n) (c : Checks F) (w : Word n) :
    F w = F (full,label w) := by
  obtain ⟨a,t⟩ := w
  have inc : sub (keep a.val t) a.val := by
    intro j u
    exact (Bool.and_eq_true _ _ |>.mp u).1
  exact (erase c a t).trans (extend h c _ _ a inc le_rfl)

theorem iff_label (h : 2 ≤ n) (F : State n R) :
    Checks F ↔ ∃ g : Mask n → R → ℂ, (∀ s, Law.mass (g s) = 1) ∧ ∀ w, F w = g (label w) := by
  constructor
  · intro c
    exact ⟨fun s => F (full,s),fun _ => c.uniform _,factor h c⟩
  · rintro ⟨g,unit,v⟩
    exact same F (fun i j e => by rw [v i,v j,e]) (fun i => by rw [v i,unit])

end ClockNetwork.Resident.Ring.Label
