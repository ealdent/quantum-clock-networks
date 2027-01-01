import GowdyVolumeUVSymmGraph

/-! # Passing a commutator identity through graph closure -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Keep the unbounded operator off the output of the probe. -/
theorem comm_close (S : Set (E × E)) (A C : E →L[ℂ] E)
    (h : ∀ x y z w : E, (x,y) ∈ S → (z,w) ∈ S →
      ⟪y,A z⟫_ℂ = ⟪x,A w + C z⟫_ℂ)
    {x y z w : E} (hx : (x,y) ∈ (Submodule.span ℂ S).topologicalClosure)
    (hz : (z,w) ∈ (Submodule.span ℂ S).topologicalClosure) :
    ⟪y,A z⟫_ℂ = ⟪x,A w + C z⟫_ℂ := by
  have hl : ∀ u v : E, (u,v) ∈ S → ⟪v,A z⟫_ℂ = ⟪u,A w + C z⟫_ℂ := by
    intro u v hu
    have hc : IsClosed {p : E × E | ⟪v,A p.1⟫_ℂ = ⟪u,A p.2 + C p.1⟫_ℂ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal (s := (Submodule.span ℂ S : Set (E × E))) ?_ hc hz
    intro p hp
    change ⟪v,A p.1⟫_ℂ = ⟪u,A p.2 + C p.1⟫_ℂ
    induction hp using Submodule.span_induction with
    | mem p hp => exact h _ _ _ _ hu hp
    | zero => simp
    | add p q _ _ hp hq =>
      simp only [Prod.fst_add,Prod.snd_add,map_add,inner_add_right] at hp hq ⊢
      rw [hp,hq]
      ring
    | smul c p _ hp =>
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,← smul_add,inner_smul_right,hp]
  have hc : IsClosed {p : E × E | ⟪p.2,A z⟫_ℂ = ⟪p.1,A w + C z⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (Submodule.span ℂ S : Set (E × E))) ?_ hc hx
  intro p hp
  change ⟪p.2,A z⟫_ℂ = ⟪p.1,A w + C z⟫_ℂ
  induction hp using Submodule.span_induction with
  | mem p hp => exact hl _ _ hp
  | zero => simp
  | add p q _ _ hp hq => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,hp,hq]
  | smul c p _ hp => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,hp]

#print axioms comm_close

end ADM.Gowdy.VolumeUV.Coherence
