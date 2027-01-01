import GowdyHistoryTest

/-! # Recover the evolution on every state from a family of symmetric graphs -/
noncomputable section
namespace ADM.Gowdy.History.Dynamics
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (D : Dynamics E) {G : ℝ → Submodule ℂ (E × E)}

theorem byParts_solution (hs : SymmetricGraphs G) (a : ℝ)
    (hd : Dense (D.strongData G a : Set E)) (v : E) :
    ByParts G (fun t => D.U a t v) := by
  have hc := D.joint.comp (show Continuous (fun t : ℝ => (a,t,v)) by fun_prop)
  refine ⟨hc,fun x z hx b => D.test_pass a x z hx.2.1 _ hd ?_ v b⟩
  intro u hu
  exact hx.pairing hs (y := fun t => D.U a t u) hu

theorem byParts_unique (hd : ∀ b, Dense (D.strongData G b : Set E))
    {y : ℝ → E} (hy : ByParts G y) (a b : ℝ) :
    y b = D.U a b (y a) := by
  have ht : EqOn (fun z => ⟪z,y b⟫_ℂ) (fun z => ⟪z,D.U a b (y a)⟫_ℂ)
      (D.strongData G b : Set E) := by
    intro z hz
    have he := hy.constant (x := fun t => D.U b t z) hz a b
    rw [D.self] at he
    change ⟪z,y b⟫_ℂ = ⟪z,D.U a b (y a)⟫_ℂ
    rw [he,← (D.U a b).inner_map_map (D.U b a z) (y a),D.comp,D.self]
  exact ext_inner_left ℂ fun z => ht.closure
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) (hd b z)

theorem byParts_iff (hs : SymmetricGraphs G) (hd : ∀ b, Dense (D.strongData G b : Set E))
    (a : ℝ) (y : ℝ → E) : ByParts G y ↔ ∀ b, y b = D.U a b (y a) := by
  refine ⟨fun hy => D.byParts_unique hd hy a,fun hy => ?_⟩
  have h := D.byParts_solution hs a (hd a) (y a)
  rw [← show y = (fun b => D.U a b (y a)) from funext hy] at h
  exact h

#print axioms byParts_solution
#print axioms byParts_unique
#print axioms byParts_iff

end ADM.Gowdy.History.Dynamics
