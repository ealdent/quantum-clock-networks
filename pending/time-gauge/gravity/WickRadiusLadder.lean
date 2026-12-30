import DeSitterWick

noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open ADM.Gowdy.Operator.Spectrum
open ADM.Gowdy.Operator.Spectrum.Occupation (Pattern vector word)

/-!
A single three-site threshold isolates the top creation path without a
particle-number decomposition of the Hilbert space. Each occupation at a
single charged site can increase by at most one per cubic action.
-/

namespace Radius

def Capped (n : ℕ) (w : Pattern) : Prop := ∀ k, (w k).1 ≤ n ∧ (w k).2 ≤ n

theorem gain_cap {n : ℕ} {x : Level} (hx : x.1 ≤ n ∧ x.2 ≤ n) (q up : Bool) :
    (gain q up x).1 ≤ n+1 ∧ (gain q up x).2 ≤ n+1 := by
  cases q <;> cases up <;> simp only [gain, if_true, Bool.false_eq_true, if_false] <;> omega

theorem target_cap {n : ℕ} {w : Pattern} (hw : Capped n w)
    (e : Catalog) (g : Triad) (q : Bool) (j : Signs) : Capped (n+1) (target e g q j w) := by
  intro k
  by_cases hk : k ∈ g.active e
  · simp only [Triad.active, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · rw [target_i]; exact gain_cap (hw _) _ _
    · rw [target_j]; exact gain_cap (hw _) _ _
    · rw [target_l]; exact gain_cap (hw _) _ _
  rw [target_away _ _ _ _ _ hk]
  exact ⟨(hw k).1.trans (Nat.le_succ _), (hw k).2.trans (Nat.le_succ _)⟩

theorem dest_cap {e : Catalog} {n : ℕ} {w : Balanced e} (hw : Capped n w.val)
    (l : Channel e) : Capped (n+1) (dest e w l).val := by
  unfold dest
  split
  · exact fun k => ⟨(hw k).1.trans (Nat.le_succ _), (hw k).2.trans (Nat.le_succ _)⟩
  · exact target_cap hw _ _ _ _

variable (e : Catalog) (g : Ordered e)

def raised : ℕ → Balanced e
  | 0 => vacant e
  | n+1 => dest e (raised n) (g,allUp,true)

theorem up_live (w : Pattern) : ladder e g.val true allUp w ≠ 0 := by
  simp [live, root_ne, count]

theorem raised_step (n : ℕ) :
    (raised e g (n+1)).val = target e g.val true allUp (raised e g n).val := by
  rw [raised, dest, dif_neg (up_live e g _)]

theorem raised_i (n : ℕ) : (raised e g n).val (g.val.i e) = (n,0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [raised_step, target_i, ih]; rfl

theorem raised_j (n : ℕ) : (raised e g n).val (g.val.j e) = (n,0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [raised_step, target_j, ih]; rfl

theorem raised_l (n : ℕ) : (raised e g n).val (g.val.l e) = (0,n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [raised_step, target_l, ih]; rfl

theorem raised_ladder (n : ℕ) :
    ladder e g.val true allUp (raised e g n).val = (√(n+1:ℝ))^3 := by
  rw [ladder, raised_i, raised_j, raised_l]
  simp only [root, count, if_true, Bool.not_true, Bool.false_eq_true, if_false,
    Nat.cast_add, Nat.cast_one]
  ring

theorem active_card (f : Triad) : (f.active e).card = 3 := by
  have hi : f.i e ∉ ({f.j e,f.l e} : Finset ℕ) := by simp [f.ij e, f.il e]
  rw [Triad.active, Finset.card_insert_of_notMem hi, Finset.card_pair (f.jl e)]

theorem active_forced {n : ℕ} {w : Balanced e} (hw : Capped n w.val) {l : Channel e}
    (hd : dest e w l = raised e g (n+1)) : l.1 = g := by
  have ha : g.val.active e ⊆ l.1.val.active e := by
    intro k hk
    by_contra hn
    have he : (raised e g (n+1)).val k = w.val k := by
      rw [← hd, dest]
      split
      · rfl
      · exact target_away _ _ _ _ _ hn
    have hc := hw k
    rw [← he] at hc
    simp only [Triad.active, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · rw [raised_i] at hc; simp at hc
    · rw [raised_j] at hc; simp at hc
    · rw [raised_l] at hc; simp at hc
  have he := Finset.eq_of_subset_of_card_le ha (by rw [active_card, active_card])
  apply EinsteinVertex.Collinear.support_injective e
  change l.1.val.support = g.val.support
  rw [← Triad.pattern_sites _ e, ← Triad.pattern_sites _ e, Triad.pattern_support,
    Triad.pattern_support, he]

private theorem force_positive {n : ℕ} {x : Level} (hx : x.1 ≤ n)
    {q up : Bool} (hg : gain q up x = (n+1,0)) : q = true ∧ up = true := by
  cases q <;> cases up <;> simp [gain] at hg ⊢ <;> omega

private theorem force_negative {n : ℕ} {x : Level} (hx : x.2 ≤ n)
    {up : Bool} (hg : gain false up x = (0,n+1)) : up = true := by
  cases up <;> simp [gain] at hg ⊢
  omega

/-- Saturation at the three charged oscillators forces a unique last step
and a unique predecessor. Even a zero-amplitude path cannot interfere. -/
theorem forced {n : ℕ} {w : Balanced e} (hw : Capped n w.val) {l : Channel e}
    (hd : dest e w l = raised e g (n+1)) :
    w = raised e g n ∧ l = (g,allUp,true) := by
  have he := active_forced e g hw hd
  rcases l with ⟨g', ⟨a,b,d⟩, q⟩
  change g' = g at he
  subst g'
  have hl : ladder e g.val q (a,b,d) w.val ≠ 0 := by
    intro hz
    rw [dest, dif_pos hz] at hd
    have hc := (hw (g.val.i e)).1
    rw [hd, raised_i] at hc
    simp at hc
  have ht : target e g.val q (a,b,d) w.val = (raised e g (n+1)).val := by
    rw [← hd, dest, dif_neg hl]
  have hi : gain q a (w.val (g.val.i e)) = (n+1,0) := by
    rw [← raised_i e g (n+1), ← ht, target_i]
  obtain ⟨rfl, rfl⟩ := force_positive (hw _).1 hi
  have hj : gain true b (w.val (g.val.j e)) = (n+1,0) := by
    rw [← raised_j e g (n+1), ← ht, target_j]
  obtain ⟨-, rfl⟩ := force_positive (hw _).1 hj
  have hk : gain false d (w.val (g.val.l e)) = (0,n+1) := by
    rw [← raised_l e g (n+1), ← ht, target_l]
    rfl
  obtain rfl := force_negative (hw _).2 hk
  refine ⟨Subtype.ext ?_, rfl⟩
  have hb := (target_back e g.val true allUp w.val hl).1
  rw [ht, raised_step] at hb
  exact hb.symm.trans (target_back e g.val true allUp _ (up_live e g _)).1

end Radius

#print axioms Radius.forced

#print axioms Radius.active_forced
#print axioms Radius.raised_ladder

end ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick
