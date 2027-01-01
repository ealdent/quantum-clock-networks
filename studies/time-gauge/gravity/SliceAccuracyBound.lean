import SliceAccuracyTests

/-! # Dimension-independent stability from affine data -/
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

/-- One constant controls all the indicated ordered products, even
when the Hilbert space and the device vary. -/
theorem bound_pairs (p : ι → ι → Prop)
    (hs : ∀ i j, p i j → pick i j ∈ Controlled R k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Device ι) (t : ℝ), 0 < t → t ≤ 1 →
      Fits R D (cost k t) → ∀ i j, p i j → ‖D.effect i * D.effect j‖ ≤ C*t := by
  classical
  let K := (Finset.univ : Finset (ι × ι)).filter (fun e => p e.1 e.2)
  obtain ⟨C,hC,hb⟩ := uniform (R:=R) (k:=k) K (fun e => pick e.1 e.2)
    (fun e he => hs _ _ (Finset.mem_filter.mp he).2)
  refine ⟨C,hC,?_⟩
  intro D t ht ht' hf i j hp
  rw [← action_pick]
  exact hb D t ht ht' hf (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)

variable {D : Device ι} {d : Finset (Test F)}

/-- Closeness of products across inequivalent oriented normal fields. -/
def Bounds (d : Finset (Test F)) (C : ℝ) : Prop :=
  ∀ (D : Device ι) (i₀ : ι) (h t : ℝ), h ≠ 0 → 0 < t → t ≤ 1 →
    Accurate d D i₀ h (cost (Fintype.card ι - 1) t) →
      ∀ i j, Label F i ≠ Label F j → ‖D.effect i * D.effect j‖ ≤ C*t

theorem Spans.bound (hd : Spans d) : ∃ C : ℝ, 0 < C ∧ Bounds d C := by
  obtain ⟨C,hC,hb⟩ := bound_pairs (fun i j => Label F i ≠ Label F j)
    (fun _ _ hn => between hd.all hn)
  refine ⟨C,hC,?_⟩
  intro D i₀ h t hh ht ht' he
  exact hb D t ht ht' (he.fits hh (pow_nonneg ht.le _))

theorem stable (F : ι → Frame) :
    ∃ d : Finset (Test F), d.card ≤ Fintype.card ι * (Fintype.card ι - 1) ∧
      Spans d ∧ (∃ C : ℝ, 0 < C ∧ Bounds d C) ∧
      ∀ (D : Device ι) (i₀ : ι) (h : ℝ), h ≠ 0 →
        (Accurate d D i₀ h 0 ↔ Ensemble.Exact F i₀ D.effect h) := by
  obtain ⟨d,hc,hd⟩ := finite_raw_sharp F
  exact ⟨d,hc,hd,Spans.bound hd,fun _ _ _ hh => Spans.exact_iff hd hh⟩
#print axioms bound_pairs
#print axioms Spans.bound
#print axioms stable

end Accuracy

end ADM.Slice
