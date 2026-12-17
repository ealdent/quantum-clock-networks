
/-!
# Review addition: one concrete instance of the tree theorem

Not part of the original repository. This text is appended to a copy of
`formal/Tree.lean` and compiled by `review/mutation_checks.py --lean`.

`Relational.Tree.tree_synchronization` has a structure argument and four
hypotheses. If the structure had no inhabitants, or the hypotheses could not
hold together, the theorem would be true for an empty reason. Here they are
all met by the smallest network: two stations joined by one balanced two-level
link. The right-hand side then evaluates to 1/2, which is the ceiling `M` for
that network.
-/
namespace ReviewSanity
open Relational Relational.Tree

theorem top_fin2_isTree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  refine ⟨SimpleGraph.connected_top, ?_⟩
  intro v c hc
  have h3 := hc.three_le_length
  have hle := List.Nodup.length_le_card hc.support_nodup
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; rfl
  rw [hlen, Fintype.card_fin] at hle
  omega

/-- Two stations, one link from station 0 to station 1. -/
def twoStations : Relational.Tree (Fin 2) Unit where
  g := ⊤
  tree := top_fin2_isTree
  pos := fun _ => 0
  neg := fun _ => 1
  adj := fun _ => by simp
  unique := fun _ _ _ => rfl
  covers := by
    intro u v huv
    refine ⟨(), ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]

abbrev Lvl : Unit → Type := fun _ => Fin 2
/-- Occupation at the positive end, and at the negative end. They sum to 1. -/
def lo : ∀ e : Unit, Lvl e → Fin 2 := fun _ j => j
def hi : ∀ e : Unit, Lvl e → Fin 2 := fun _ j => 1 - j
/-- Density matrix of the balanced link in the occupation basis. -/
noncomputable def rho : ∀ e : Unit, Lvl e → Lvl e → ℂ := fun _ _ _ => 1/2

/-- Every link has width 1. -/
def width : Unit → ℤ := fun _ => 1

theorem lo_hi : ∀ (e : Unit) (j : Lvl e), (↑(lo e j).val : ℤ) + (hi e j).val = width e := by
  intro e j
  fin_cases j <;> simp [lo, hi, width]

theorem labels_injective : ∀ e : Unit, Function.Injective (labels lo e) := by
  intro e i j hij
  simpa [labels, lo, Fin.ext_iff] using hij

theorem rho_trace : ∀ e : Unit, ∑ j, ‖rho e j j‖ = 1 := by
  intro e
  simp [rho]

theorem rho_symm : ∀ (e : Unit) (i j : Lvl e), ‖rho e i j‖ = ‖rho e j i‖ := fun _ _ _ => rfl

theorem rho_nonneg : ∀ (e : Unit) (i j : Lvl e), rho e i j = (‖rho e i j‖ : ℂ) := by
  intro e i j
  simp [rho]

/-- Its right-hand side is 1/2. -/
theorem rhs_value :
    (∏ e ∈ Finset.univ.filter (fun e => ¬(twoStations.side e 0 ↔ twoStations.side e 1)),
        link (charge (labels lo)) (mag rho) e 1 : ℝ) = 1/2 := by
  have h0 : twoStations.side () 0 := twoStations.pos_side ()
  have h1 : ¬ twoStations.side () 1 := twoStations.neg_not_side ()
  have hf : Finset.univ.filter (fun e : Unit => ¬(twoStations.side e 0 ↔ twoStations.side e 1))
      = {()} := by
    ext e
    cases e
    simp [h0, h1]
  rw [hf, Finset.prod_singleton]
  simp [link, charge, mag, labels, lo, rho, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The theorem applied to this network, for the contrast between the two stations:
the summed branch moments equal 1/2. -/
theorem instance_value :
    ∑ t : Fin 2 → Unit → Fin 2, twoStations.branchMoment lo hi rho t 0 1 1 = ((1/2 : ℝ) : ℂ) := by
  have h := twoStations.tree_synchronization lo hi width lo_hi rho
    labels_injective rho_trace rho_symm rho_nonneg 0 1 1
  rw [rhs_value] at h
  convert h

end ReviewSanity

#print axioms ReviewSanity.instance_value
