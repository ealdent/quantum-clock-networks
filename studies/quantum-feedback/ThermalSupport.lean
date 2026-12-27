import Std

/-!
Zero-energy limits of approximate policy laws in F5. All cells can
have different option alphabets. A table has "mass" when its limiting
probability is positive, and an entry is "valid" when the limiting
policy admits it. The slice bounds and sequential compactness are
separate analytic arguments. The ratio statement is for the density
relative to the product law of reachable entries, fixing the rest.
-/
namespace ThermalSupport
variable {I : Type} {X : I → Type}
abbrev Table (X : I → Type) := (i : I) → X i

structure Rule (X : I → Type) where
  active : Table X → I → Prop
  stable : ∀ x y, (∀ i, active x i → x i = y i) → active x = active y
  valid : (i : I) → X i → Prop

variable (G : Rule X)
def Only (i : I) (x y : Table X) : Prop := ∀ j, j ≠ i → x j = y j
def Good (x : Table X) := ∀ i, G.valid i (x i)
def Reach (i : I) := ∃ x, Good G x ∧ G.active x i
def Allowed (x : Table X) := ∀ i, Reach G i → G.valid i (x i)

/-- Lifting to a supported witness table changes no active cells. -/
theorem lift (x u : Table X) (all : Good G u)
    (h : ∀ i, Reach G i → x i = u i) :
    G.active x = G.active u ∧ (∀ i, G.active x i → Reach G i) := by
  have e := G.stable u x (fun i hi => (h i ⟨u,all,hi⟩).symm)
  exact ⟨e.symm,fun i hx => ⟨u,all,by rw [e]; exact hx⟩⟩

theorem enabled (x y : Table X) (i : I) (step : Only i x y)
    (on : G.active x i) : G.active y i := by
  apply Classical.byContradiction
  intro hy
  have eq := G.stable y x (fun j a => (step j (fun e => by subst j; contradiction)).symm)
  rw [eq] at hy
  contradiction

variable [DecidableEq I]
def setEntry (x : Table X) (i : I) (a : X i) : Table X :=
  fun j => if h : i = j then h ▸ a else x j

theorem changed (x : Table X) (i : I) (a : X i) : setEntry x i a i = a := by simp [setEntry]
theorem no_other (x : Table X) (i : I) (a : X i) : Only i x (setEntry x i a) := by
  intro j ne
  simp [setEntry,ne.symm]

/-- A supported witness for activation lets us force the original
occupant of that cell to be supported, even when initially hidden. -/
theorem reachable_entry (mass : Table X → Prop)
    (seen : ∀ x i, mass x → G.active x i → G.valid i (x i))
    (move : ∀ x y i, mass x → G.active x i → Only i x y → G.valid i (y i) → mass y)
    (i : I) (w : Table X) (wg : Good G w) (hit : G.active w i)
    (x : Table X) (mx : mass x)
    (L : List I) (all : ∀ j, x j ≠ w j → j ∈ L) :
    G.valid i (x i) := by
  classical
  by_cases on : G.active x i
  · exact seen _ _ mx on
  have need : ∃ j, G.active x j ∧ x j ≠ w j := by
    apply Classical.byContradiction
    intro no
    have eq := G.stable x w (fun j h => Classical.byContradiction fun v => no ⟨j,h,v⟩)
    rw [eq] at on
    contradiction
  obtain ⟨j,h,d⟩ := need
  have ij : i ≠ j := fun e => by subst j; contradiction
  let y := setEntry x j (w j)
  have step : Only j x y := no_other _ _ _
  have my := move x y j mx h step (by rw [show y j = w j from changed _ _ _]; exact wg j)
  have smaller : ∀ k, y k ≠ w k → k ∈ L.erase j := by
    intro k ne
    by_cases e : k = j
    · subst k; exact absurd (changed _ _ _) ne
    · exact (List.mem_erase_of_ne e).mpr (all k (fun a => ne ((step k e).symm.trans a)))
  have mem := all j d
  have len := List.length_erase_of_mem mem
  have pos := List.length_pos_of_mem mem
  rw [step i ij]
  exact reachable_entry mass seen move i w wg hit y my (L.erase j) smaller
termination_by L.length
decreasing_by omega

variable {R : Type} (ratio : Table X → R)
def StableRatio : Prop := ∀ x y i, Allowed G x → Allowed G y →
  G.active x i → Only i x y → ratio x = ratio y

/-- When two allowed tables differ only at a reachable cell, change the
pair towards a witness until that cell is active. The comparison of
their ratios then propagates back to the original pair. -/
theorem reset_ratio (ok : StableRatio G ratio)
    (i : I) (w : Table X) (wg : Good G w) (hit : G.active w i)
    (x y : Table X) (gx : Allowed G x) (gy : Allowed G y) (one : Only i x y)
    (L : List I) (all : ∀ j, j ≠ i → x j ≠ w j → j ∈ L) :
    ratio x = ratio y := by
  classical
  by_cases on : G.active x i
  · exact ok x y i gx gy on one
  have need : ∃ j, G.active x j ∧ x j ≠ w j := by
    apply Classical.byContradiction
    intro no
    have eq := G.stable x w (fun j h => Classical.byContradiction fun v => no ⟨j,h,v⟩)
    rw [eq] at on
    contradiction
  obtain ⟨j,h,d⟩ := need
  have ji : j ≠ i := fun e => by subst j; contradiction
  have eq := G.stable x y (fun k hk => one k (fun e => by subst k; contradiction))
  let a := setEntry x j (w j)
  let b := setEntry y j (w j)
  have ax : Only j x a := no_other _ _ _
  have byy : Only j y b := no_other _ _ _
  have next : Only i a b := by
    intro k ki
    by_cases e : k = j
    · subst k; simp [a,b,changed]
    · exact (ax k e).symm.trans ((one k ki).trans (byy k e))
  have keep (z : Table X) (okz : Allowed G z) : Allowed G (setEntry z j (w j)) := by
    intro k reach
    by_cases eq : k=j
    · subst k; rw [changed]; exact wg j
    · rw [← no_other z j (w j) k eq]; exact okz k reach
  have ga := keep x gx
  have gb := keep y gy
  have smaller : ∀ k, k ≠ i → a k ≠ w k → k ∈ L.erase j := by
    intro k ki ne
    by_cases e : k = j
    · subst k; exact absurd (changed _ _ _) ne
    · exact (List.mem_erase_of_ne e).mpr (all k ki (fun p => ne ((ax k e).symm.trans p)))
  have mem := all j ji d
  have len := List.length_erase_of_mem mem
  have pos := List.length_pos_of_mem mem
  have he := reset_ratio ok i w wg hit a b ga gb next (L.erase j) smaller
  exact (ok x a j gx ga h ax).trans (he.trans (ok y b j gy gb (by rw [← eq]; exact h) byy).symm)
termination_by L.length
decreasing_by omega

theorem constant_ratio (ok : StableRatio G ratio) (N : List I)
    (all : ∀ i, i ∈ N) (x y : Table X) (gx : Allowed G x) (gy : Allowed G y)
    (L : List I) (diff : ∀ i, x i ≠ y i → i ∈ L ∧ Reach G i) : ratio x = ratio y := by
  induction L generalizing x with
  | nil =>
    have eq : x=y := by
      funext i
      exact Classical.byContradiction fun h => List.not_mem_nil (diff i h).1
    rw [eq]
  | cons i l ih =>
    by_cases eq : x i = y i
    · apply ih x gx
      intro j d
      have h : j ≠ i := fun e => by subst j; contradiction
      exact ⟨by simpa [h] using (diff j d).1,(diff j d).2⟩
    obtain ⟨w,wg,hit⟩ := (diff i eq).2
    let z := setEntry x i (y i)
    have one : Only i x z := no_other _ _ _
    have gz : Allowed G z := by
      intro k reach
      by_cases e : k=i
      · subst k; rw [show z i = y i from changed _ _ _]; exact gy i reach
      · rw [← one k e]; exact gx k reach
    have a := reset_ratio G ratio ok i w wg hit x z gx gz one N (fun j _ _ => all j)
    refine a.trans (ih z gz ?_)
    intro j d
    by_cases e : j=i
    · subst j; exact absurd (changed _ _ _) d
    · have b := diff j (fun f => d ((one j e).symm.trans f))
      exact ⟨by simpa [e] using b.1,b.2⟩

#print axioms lift
#print axioms enabled
#print axioms changed
#print axioms no_other
#print axioms reachable_entry
#print axioms reset_ratio
#print axioms constant_ratio
end ThermalSupport
