import GowdyHistoryWeak

/-! # Dense strong trajectories determine all continuous weak solutions -/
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
    (D : Dynamics E) (H : ℝ → LinearPMap ℂ E E)

structure Generates : Prop where
  dense : ∀ b, Dense ((H b).domain : Set E)
  strong : ∀ a, ∀ z : (H a).domain, ∀ b, ∃ h : D.U a b z.val ∈ (H b).domain,
    HasDerivAt (fun t => D.U a t z.val) ((-Complex.I) • H b ⟨D.U a b z.val,h⟩) b

variable {D H}

theorem Generates.solution (h : D.Generates H) (a : ℝ) (x : E) :
    Weak H (fun b => D.U a b x) := by
  have hy := D.joint.comp (show Continuous (fun t : ℝ => (a,t,x)) by fun_prop)
  change Continuous (fun t => D.U a t x) at hy
  refine ⟨hy,?_⟩
  intro b z
  have he : (fun t => ⟪D.U b t z.val,D.U a t x⟫_ℂ) = fun _ => ⟪z.val,D.U a b x⟫_ℂ := by
    funext t
    rw [← D.comp a b t x,LinearIsometryEquiv.inner_map_map]
  obtain ⟨h0,hd⟩ := h.strong b z b
  have eq : (⟨D.U b b z.val,h0⟩ : (H b).domain) = z := Subtype.ext (D.self _ _)
  rw [eq] at hd
  have hv := (variation_iff hd hy.continuousAt).mpr (by rw [he]; exact hasDerivAt_const _ _)
  rwa [D.self] at hv

theorem Generates.unique (h : D.Generates H) {y : ℝ → E} (hy : Weak H y) (a b : ℝ) :
    y b = D.U a b (y a) := by
  have ht : EqOn (fun z => ⟪z,y b⟫_ℂ) (fun z => ⟪z,D.U a b (y a)⟫_ℂ)
      ((H b).domain : Set E) := by
    intro z hz
    have he := hy.constant (x := fun t => D.U b t z) (h.strong b ⟨z,hz⟩) a b
    rw [D.self] at he
    change ⟪z,y b⟫_ℂ = ⟪z,D.U a b (y a)⟫_ℂ
    rw [he,← (D.U a b).inner_map_map (D.U b a z) (y a),D.comp,D.self]
  exact ext_inner_left ℂ fun z => ht.closure
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) (h.dense b z)

theorem Generates.weak_iff (h : D.Generates H) (a : ℝ) (y : ℝ → E) :
    Weak H y ↔ ∀ b, y b = D.U a b (y a) := by
  refine ⟨fun hy => h.unique hy a,fun hy => ?_⟩
  have he := h.solution a (y a)
  rw [← show y = (fun b => D.U a b (y a)) from funext hy] at he
  exact he

#print axioms Generates
#print axioms Generates.solution
#print axioms Generates.unique
#print axioms Generates.weak_iff

end ADM.Gowdy.History.Dynamics
