import Formal.ClockWindowCertClosed

/-!
In G real dimensions at most |G|+1 nodes suffice. A finite union
of compact projections contains every feasible radius in a bounded
interval and yields a genuine minimum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

variable [Fintype G] {U : ℝ}

theorem represented (b : r ∈ Set.Icc 0 U) (f : feasible ω r) :
    ∃ n ≤ Fintype.card G + 1, r ∈ spans ω U n := by
  obtain ⟨J,k,z,p,m,c,u,e,y⟩ := eq_pos_convex_span_of_mem_convexHull f
  have d (i : J) : ∃ t ∈ Set.Icc 0 r, curve ω t = z i := m (Set.mem_range_self i)
  choose t h w using d
  have j := c.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Module.finrank_pi] at j
  let l := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,j,⟨r,p ∘ l,t ∘ l⟩,⟨⟨b,⟨fun i => (u _).le,?_⟩,?_⟩,
    ⟨fun i => (h _).2,?_⟩⟩,rfl⟩
  · exact (Equiv.sum_comp l p).trans e
  · exact fun i => ⟨(h _).1, (h _).2.trans b.2⟩
  · change ∑ i, p (l i) • curve ω (t (l i)) = 0
    simp_rw [w]
    exact (Equiv.sum_comp l (fun i => p i • z i)).trans y

theorem compact_radii (ω : G → ℝ) (U : ℝ) :
    IsCompact {r ∈ Set.Icc 0 U | feasible ω r} := by
  have h : {r ∈ Set.Icc 0 U | feasible ω r} =
      ⋃ n ∈ Set.Iic (Fintype.card G + 1), spans ω U n := by
    ext r
    rw [Set.mem_iUnion₂]
    exact ⟨fun g => let ⟨n,j,k⟩ := represented g.1 g.2; ⟨n,j,k⟩,fun ⟨_,_,q⟩ => sufficient_plan q⟩
  rw [h]
  exact (Set.finite_Iic _).isCompact_biUnion (fun n _ => compact ω U n)

theorem attainment (u : 0 ≤ U) (h : feasible ω U) :
    ∃ r, IsLeast {x | 0 ≤ x ∧ feasible ω x} r := by
  obtain ⟨r,⟨⟨d,b⟩,v⟩,s⟩ := (compact_radii ω U).exists_isLeast ⟨U,⟨u,le_rfl⟩,h⟩
  refine ⟨r,⟨d,v⟩,?_⟩
  intro x g
  rcases le_total x U with k|k
  · exact s ⟨⟨g.1,k⟩,g.2⟩
  exact b.trans k

end ClockNetwork.WindowCert
