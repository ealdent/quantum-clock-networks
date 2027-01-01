import SliceWeylPulseGenerator
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Essential self-adjointness in the two-copy Hilbert graph norm -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

variable (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)
open scoped InnerProduct

abbrev GraphSpace := WithLp 2 (Space × Space)

def coreGraph : Submodule ℂ GraphSpace :=
  LinearMap.range ((WithLp.prodContinuousLinearEquiv 2 ℂ Space Space).symm.toLinearMap.comp
    (embed.toLinearMap.prod (embed.toLinearMap.comp (radiation a ha h0))))

theorem mem_coreGraph (v : GraphSpace) :
    v ∈ coreGraph ha h0 ↔ ∃ x : Core,
      WithLp.toLp 2 (embed x,embed (radiation a ha h0 x)) = v := Iff.rfl

theorem mem_orthogonal (v : GraphSpace) :
    v ∈ (coreGraph ha h0)ᗮ ↔ Weak ha h0 v.ofLp.2 (-v.ofLp.1) := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h x
    have g := h _ ((mem_coreGraph ha h0 _).mpr ⟨x,rfl⟩)
    rw [WithLp.prod_inner_apply] at g
    rw [inner_neg_right,eq_neg_iff_add_eq_zero,add_comm]
    exact g
  · intro h w hw
    obtain ⟨x,rfl⟩ := (mem_coreGraph ha h0 w).mp hw
    rw [WithLp.prod_inner_apply]
    change ⟪embed x,v.ofLp.1⟫_ℂ + ⟪embed (radiation a ha h0 x),v.ofLp.2⟫_ℂ = 0
    rw [h x,inner_neg_right,add_neg_cancel]

theorem Weak.symmetry {x y u v : Space} (h : Weak ha h0 x y) (g : Weak ha h0 u v) :
    ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ := by
  obtain ⟨w,rfl,rfl⟩ := (generator_graph ha h0 x y).mpr h
  obtain ⟨z,rfl,rfl⟩ := (generator_graph ha h0 u v).mpr g
  exact (generator ha h0).symm w z

theorem closure_iff (v : GraphSpace) :
    v ∈ (coreGraph ha h0).topologicalClosure ↔ Weak ha h0 v.ofLp.1 v.ofLp.2 := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  constructor
  · intro h x
    let y := embed (radiation a ha h0 x)
    let w : GraphSpace := WithLp.toLp 2 (-y,embed x)
    have hw : w ∈ (coreGraph ha h0)ᗮ := by
      rw [mem_orthogonal]
      change Weak ha h0 (embed x) (- -y)
      rw [neg_neg]
      exact fun u => radiation_sym ha h0 u x
    have h1 := h _ hw
    rw [WithLp.prod_inner_apply] at h1
    change ⟪-y,v.ofLp.1⟫_ℂ + ⟪embed x,v.ofLp.2⟫_ℂ = 0 at h1
    rw [inner_neg_left,neg_add_eq_zero] at h1
    exact h1
  · intro h w hw
    have he := Weak.symmetry ha h0 ((mem_orthogonal ha h0 w).mp hw) h
    rw [inner_neg_left] at he
    rw [WithLp.prod_inner_apply,← he,add_neg_cancel]

/-- The closure of the initial graph is the whole self-adjoint generator graph. -/
theorem selfadjoint_closure (x y : Space) :
    WithLp.toLp 2 (x,y) ∈ (coreGraph ha h0).topologicalClosure ↔
      ∃ v : ↥(generator ha h0).D, v.val = x ∧ (generator ha h0).H v = y := by
  rw [closure_iff,generator_graph]
  rfl

#print axioms closure_iff
#print axioms selfadjoint_closure

end ADM.Slice.Tidal.Fock.Pulse
