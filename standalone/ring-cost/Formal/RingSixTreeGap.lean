import Formal.RingSixTrees

/-!
The chart, the terminal alternative and the two-scale argument give
an obstruction to arbitrarily small loss for each tree with two
isolated stations.
-/
noncomputable section
namespace RingSix
open RingObservation TreeKind

theorem trunk_ex {v : Roll ℂ} {P Q : M ℂ} (k : TreeKind) (p : Full P) (q : Full Q)
    (d : UniformExcept (trunk v k) (tails k P Q)) : False := by
  cases k
  · exact full_fan (L := firstTree v) (R := lastTree v) (G := starTree v) (W := midTree v)
      (P := P) (Q := Q) ⟨p,q,d⟩
  · exact full_path (U := poleTree v) (W := midTree v) (N := bendTree v) (R := lastTree v)
      (P := P) (Q := Q) ⟨p,q,d⟩
  · exact full_bridge (L := firstTree v) (R := endCross v) (U := firstCross v) (V := lastCross v)
      (P := P) (Q := Q) ⟨p,q,d⟩
  · exact full_parallel (L := firstTree v) (R := endCross v) (U := firstCross v) (V := lastCross v) p q d

theorem tails_nonzero {v : Roll ℂ} {k : TreeKind} {c : ℂ} (nz : c ≠ 0)
    (p : ∀ h a b, trunk v k 0 1 h a b * tails k (partP v) (partQ v) 0 1 h a b = c) :
    Full (partP v) ∧ Full (partQ v) := by
  have n (h a b) := right_ne_zero_of_mul ((p h a b).trans_ne nz)
  by_cases t : k = crossed
  · constructor
    · intro i j
      exact left_ne_zero_of_mul (by simpa [tails,t] using n (i,j) 0 0 : partP v i j*partQ v 0 0 ≠ 0)
    intro i j
    exact right_ne_zero_of_mul (by simpa [tails,t] using n (0,0) i j : partP v 0 0*partQ v i j ≠ 0)
  constructor
  · intro i j
    exact left_ne_zero_of_mul (by simpa [tails,t] using n (i,0) j 0 : partP v i j*partQ v 0 0 ≠ 0)
  intro i j
  exact right_ne_zero_of_mul (by simpa [tails,t] using n (0,i) 0 j : partP v 0 0*partQ v i j ≠ 0)

theorem divide_tails {P Q : M ℂ} {c : ℂ} (p : Full P) (q : Full Q)
    (k : TreeKind) (i j h a b) (z : ℂ) :
    z * tails k P Q i j h a b = c ↔ z =
      tails k (fun x y => c/P x y) (fun x y => (Q x y)⁻¹) i j h a b := by
  have w (s t : ℂ) (u : s ≠ 0) (v : t ≠ 0) : z * (s*t) = c ↔ z = c/s*t⁻¹ := by
    rw [← eq_div_iff (mul_ne_zero u v)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    rw [mul_comm t⁻¹,mul_assoc]
  unfold tails
  split <;> exact w _ _ (p _ _) (q _ _)

variable {E S I : Type} [Fintype E] [DecidableEq E] [Fintype S] {B : Basis E S I}
    {k : TreeKind} (c : Chart B (treeFaces k) (treeWire k))

include c in
omit [DecidableEq E] in
theorem tree_fixes : Fixes B := by
  intro v x nz h
  have ordinary' (i j r a b) (m : ¬(j = i ∧ r = hh i ∧ a = i ∧ b = i)) :
      trunk (c.roll v) k i j r a b * tails k (partP (c.roll v)) (partQ (c.roll v)) i j r a b = x := by
    rw [← total_tree,← c.full]
    exact h _ (spell_ordinary _ (tree_mixed m))
  obtain ⟨p,q⟩ := tails_nonzero nz (fun r a b => ordinary' 0 1 r a b (by simp))
  by_contra! n
  apply trunk_ex (v := c.roll v) k (P := fun a b => x / partP (c.roll v) a b)
    (Q := fun a b => (partQ (c.roll v) a b)⁻¹) (fun _ _ => div_ne_zero nz (p _ _))
    (fun _ _ => inv_ne_zero (q _ _))
  refine ⟨fun i j r a b m => (divide_tails p q _ _ _ _ _ _ _).mp (ordinary' i j r a b m),?_⟩
  intro i d
  have z := (divide_tails p q k i i (hh i) i i _).mpr d
  rw [← total_tree,← c.full,tree_solid] at z
  apply n i
  rcases casesD i with rfl|rfl
  · simpa [spell_zero] using z
  simpa [spell_one] using z

omit [DecidableEq E] in
theorem tree_corner (v : Local E I K) (i : D) :
    ray v (plain B (spell c.edge (solid i))) =
      trunk (c.roll v) k i i (hh i) i i * (partP (c.roll v) i i * partQ (c.roll v) i i) := by
  rw [← tree_solid i,c.full,total_tree,tails_corner]

theorem Same.drop {x y e : K} (p : x*y ≍ₛ e) (d : Strong y) : x ≍ₛ e := by
  simpa only [mul_inv_cancel_right₀ d.ne] using p.right d.inv

variable [Fintype I] {L : Type} [Fintype L] {G : ArrayAt E I K}
    {r : Local E I K} {t : L → Local E I K} {e : K}

theorem tree_window (w : Window (c.screen (treeCover k)) G t r e) : False := by
  let v := c.roll (picked G r)
  have b (i h f) : Bdd (v i h f) := w.probe.bounded _ _
  have z (i : D) :
      Strong (trunk v k i i (hh i) i i) ∧ Strong (partP v i i * partQ v i i) := by
    apply Strong.of_mul _ (trunk_bdd b _ _ _ _ _ _) ((b _ _ _).mul (b _ _ _))
    change Strong (trunk v k i i (hh i) i i * (partP v i i * partQ v i i))
    unfold v
    rw [← tree_corner]
    rcases casesD i with rfl|rfl
    · rw [spell_zero]; exact w.low
    rw [spell_one]; exact w.high
  have y (i j h a b) (n : ¬(j = i ∧ h = hh i ∧ a = i ∧ b = i)) : trunk v k i j h a b ≍ₛ e := by
    have d := w.other _ (spell_ordinary c.edge (tree_mixed n))
    rw [c.frozen,frozen_tree] at d
    exact d.drop (z 0).2
  exact trunk_peaks b k (e := e) ⟨w.small,w.nz,
    fun i => ⟨(z i).1,fun h a b m => y i i h a b (fun f => m f.2)⟩,
    fun i j n h a b => y i j h a b (fun f => n f.1.symm)⟩

include c in
theorem tree_gap [Nonempty I] [Nonempty E] [Nonempty S] [DecidableEq I]
    {R : RingHaar.Ring E} (b : CanAlign B) : ¬ Near B R := by
  intro n
  obtain ⟨G,t,r,e,w⟩ := n.window ((tree_fixes c).one b) (c.screen (treeCover k))
  exact tree_window c w

end RingSix
