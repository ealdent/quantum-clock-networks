import SliceLinearRepair
import SliceLinearGroup

/-! # Return the representative tests to the original common patch -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}
variable {B : Submodule ℝ (Row ι)}

variable {σ : Type} [Fintype σ] {s : ι → σ} {t : σ → ι}
  {e : Finset (Test (representatives F t))} {d : Finset (Test F)} {D : Device ι} {δ : ℝ}

/-- Pullback of an ordered coefficient row along an outcome map. -/
def pullRow (s : ι → σ) : Row σ →ₗ[ℝ] Row ι where
  toFun w p := w (s p.1,s p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype σ] in
theorem Spans.ungrouped (he : Spans e) (hL : ∀ i, Label F i = Label F (t (s i)))
    (hd : ∀ T ∈ e, ungroup s T ∈ d) : Spans d := by
  let B := Submodule.span ℝ (raw '' (↑d : Set (Test F)))
  have eq (T : Test (representatives F t)) : pullRow s (raw T) = raw (ungroup s T) := by
    funext p
    exact (raw_ungroup hL T p.1 p.2).symm
  have hm : Submodule.span ℝ (raw '' (↑e : Set (Test (representatives F t)))) ≤
      B.comap (pullRow s) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,hT,rfl⟩
    change pullRow s (raw T) ∈ B
    rw [eq]
    exact Submodule.subset_span ⟨_,hd T hT,rfl⟩
  intro T
  let U : Test (representatives F t) := ⟨T.z,fun _ => T.hz,T.k,T.m⟩
  have hr : pullRow s (raw U) ∈ B := hm (he U)
  rw [eq] at hr
  exact hr

theorem Fits.group [DecidableEq σ] (hf : Fits (raw '' (↑d : Set (Test F))) D δ)
    (hL : ∀ i, Label F i = Label F (t (s i))) (hd : ∀ T ∈ e, ungroup s T ∈ d) :
    Fits (raw '' (↑e : Set (Test (representatives F t)))) (groupDevice D s) δ := by
  rintro _ ⟨T,hT,rfl⟩
  rw [action_ungroup hL]
  exact hf _ ⟨_,hd T hT,rfl⟩

def Refines [DecidableEq σ] (F : ι → Frame) (s : ι → σ) (D : Device ι)
    (Q : σ → Op D.H) (ε : ℝ) : Prop :=
  ∃ R : ι → Op D.H, (∀ i, IsSelfAdjoint (R i)) ∧ (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) ∧
    (∑ i, R i = 1) ∧ Compatible F R ∧ (∀ i₀ h, Ensemble.Exact F i₀ R h) ∧
    (∀ u, grouped s R u = Q u) ∧ ∀ i, ‖R i - D.effect i‖ ≤ 2 * Real.sqrt ε + ε
#print axioms Spans.ungrouped
#print axioms Fits.group

end Accuracy

end ADM.Slice
