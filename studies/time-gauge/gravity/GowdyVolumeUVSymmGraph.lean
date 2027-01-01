import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # Closed symmetric graphs from test pairs -/

namespace ADM.Gowdy.VolumeUVGraph
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem close_right (S : Set (E × E)) (x y : E)
    (h : ∀ z w : E, (z,w) ∈ S → ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ) (z w : E)
    (hz : (z,w) ∈ (Submodule.span ℂ S).topologicalClosure) :
    ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ := by
  have hc : IsClosed {p : E × E | ⟪y,p.1⟫_ℂ = ⟪x,p.2⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  refine closure_minimal (s := (Submodule.span ℂ S : Set (E × E))) ?_ hc hz
  intro p hp
  change ⟪y,p.1⟫_ℂ = ⟪x,p.2⟫_ℂ
  induction hp using Submodule.span_induction with
  | mem p hp => exact h p.1 p.2 hp
  | zero => simp
  | add p q _ _ hp hq => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hp, hq]
  | smul c p _ hp => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, hp]

/-- Symmetry on the test pairs extends to the closed linear relation. -/
theorem close_symmetric (S : Set (E × E))
    (hs : ∀ x y z w : E, (x,y) ∈ S → (z,w) ∈ S → ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ)
    (x y z w : E) (hx : (x,y) ∈ (Submodule.span ℂ S).topologicalClosure)
    (hz : (z,w) ∈ (Submodule.span ℂ S).topologicalClosure) :
    ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ := by
  refine close_right S x y (fun p q hp => ?_) z w hz
  have he := close_right S p q (fun u v hu => hs p q u v hp hu) x y hx
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he.symm

/-- The vertical part of a symmetric relation with dense domain is trivial. -/
theorem symmetric_zero (G : Submodule ℂ (E × E)) (hd : Dense {x : E | ∃ y, (x,y) ∈ G})
    (hs : ∀ x y z w : E, (x,y) ∈ G → (z,w) ∈ G → ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ)
    (y : E) (hy : (0,y) ∈ G) : y = 0 := by
  have hc : IsClosed {x : E | ⟪y,x⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine closure_minimal ?_ hc (hd y)
  rintro x ⟨w,hx⟩
  exact (hs 0 y x w hy hx).trans (inner_zero_left w)

/-- The associated partial linear map has exactly the prescribed graph. -/
theorem symmetric_eq (G : Submodule ℂ (E × E)) (hd : Dense {x : E | ∃ y, (x,y) ∈ G})
    (hs : ∀ x y z w : E, (x,y) ∈ G → (z,w) ∈ G → ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ) :
    G.toLinearPMap.graph = G := by
  apply G.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ hxy (hx : x = 0)
  subst x
  exact symmetric_zero G hd hs y hxy

#print axioms close_symmetric
#print axioms symmetric_zero
#print axioms symmetric_eq

end ADM.Gowdy.VolumeUVGraph
