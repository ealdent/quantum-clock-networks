import JetWardLimitBaire
import JetWardLimitBlowup

/-! # One-normal weak continuity on the invariant domain suffices -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1450000

/-- Continuity at zero in smooth test functions, for scalar linear rows. -/
def Small (a : R → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ f : R, Jets m δ f → |a f| < ε

theorem Small.sub {a b : R → ℝ} (ha : Small a) (hb : Small b) :
    Small (fun f => a f - b f) := by
  intro ε he
  obtain ⟨m,δ,hδ,hA⟩ := ha _ (half_pos he)
  obtain ⟨k,η,hη,hB⟩ := hb _ (half_pos he)
  refine ⟨max m k,min δ η,lt_min hδ hη,fun f hf => ?_⟩
  have h₁ := hA f (fun i hi x => (hf i (hi.trans (le_max_left m k)) x).trans (min_le_left _ _))
  have h₂ := hB f (fun i hi x => (hf i (hi.trans (le_max_right m k)) x).trans (min_le_right _ _))
  exact (abs_sub _ _).trans_lt (by linarith)

namespace Stage
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Stage E}

def Smeared (A : Stage E) : Prop := ∀ v w : E, Small fun f => ⟪v,A.H f w⟫_ℝ

namespace Smeared
variable (ha : A.Smeared)
include ha

theorem left (v w : E) (g : R) : Small fun f => ⟪v,A.bracket f g w⟫_ℝ := by
  simp_rw [bracket_apply,inner_sub_right,← A.symm g]
  exact (ha _ _).sub (ha _ _)

theorem right (v w : E) (f : R) : Small fun g => ⟪v,A.bracket f g w⟫_ℝ := by
  simp_rw [bracket_apply,inner_sub_right,← A.symm f]
  exact (ha _ _).sub (ha _ _)

theorem first (v : E) (g h : R) : Small fun f => ⟪v,A.nest f g h⟫_ℝ := by
  simp_rw [nest,inner_sub_right,← A.symm h]
  exact (ha.left _ _ _).sub (ha.left _ _ _)

theorem second (v : E) (f h : R) : Small fun g => ⟪v,A.nest f g h⟫_ℝ := by
  simp_rw [nest,inner_sub_right,← A.symm h]
  exact (ha.right _ _ _).sub (ha.right _ _ _)

theorem third (v : E) (f g : R) : Small fun h => ⟪v,A.nest f g h⟫_ℝ := by
  have eq : (fun h => ⟪v,A.nest f g h⟫_ℝ) =
      (fun h => ⟪v,A.nest f h g⟫_ℝ - ⟪v,A.nest g h f⟫_ℝ) := by
    funext h
    rw [A.jacobi f g h,inner_sub_right]
  rw [eq]
  exact (ha.second _ _ _).sub (ha.second _ _ _)

end Smeared
end Stage

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E}

def Smeared (A : Scheme E) : Prop := ∀ n, (A n).Smeared

theorem Smeared.two (ha : Smeared A) : Regular (fun n => (A n).two) := by
  intro n f i v
  change Small (fun g => ⟪v,(A n).two (Function.update f i g)⟫_ℝ)
  fin_cases i <;> simp [Stage.two_apply]
  · exact (ha n).left _ _ _
  · exact (ha n).right _ _ _

theorem Smeared.three (ha : Smeared A) : Regular (fun n => (A n).three) := by
  intro n f i v
  change Small (fun g => ⟪v,(A n).three (Function.update f i g)⟫_ℝ)
  have h02 : (2:Fin 3) ≠ 0 := by decide
  fin_cases i <;> simp [Stage.three_apply,h02,h02.symm]
  · exact (ha n).first _ _ _
  · exact (ha n).second _ _ _
  · exact (ha n).third _ _ _

/-- A separate binary result, without hypotheses on the triple bracket. -/
theorem binary (hw : WeakAt A 2 0) (hc : Caps (fun n => (A n).two))
    (hr : Lower (fun n => (A n).two)) (hs : Spatial (fun n => (A n).two))
    (f g : R) : Fades fun n => (A n).bracket f g (A n).seed :=
  pair hc (hr.equibounded hc).growth (localize_two hw.binary) hs
    (fun n => (A n).alternating) f g

/-- For arity three only the two depth-six matrix tests are needed.
No control of the seed bracket and no Ward law for it are required. -/
theorem ternary (h₁ : WeakAt A 3 1) (h₀ : WeakAt A 4 0)
    (hc : Caps (fun n => (A n).three)) (hr : Lower (fun n => (A n).three))
    (hs : Spatial (fun n => (A n).three)) (f g h : R) :
    Fades fun n => (A n).nest f g h :=
  tree 0 (by decide) hc (hr.equibounded hc).growth
    (localize_three (h₁.ternary h₀)) hs ![f,g,h]

theorem regulated (hw : WeakLocal A) (hr : Smeared A)
    (hc₂ : Caps (fun n => (A n).two)) (hc₃ : Caps (fun n => (A n).three))
    (hs₂ : Spatial (fun n => (A n).two)) (hs₃ : Spatial (fun n => (A n).three)) : Collapse A :=
  collapse hw hc₂ hc₃ (hr.two.growth hc₂) (hr.three.growth hc₃) hs₂ hs₃

#print axioms binary
#print axioms ternary
#print axioms regulated
end ADM.Quantum.JetWard.Regulated
