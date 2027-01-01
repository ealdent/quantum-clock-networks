import TorusUnitaryMajorant

/-! # Run the initial endpoint back along a segment. -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Core
attribute [local instance] Path.realE
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a M d : ℝ} {l : Filter ι}

def back (A : Path E) (κ s t : ℝ) (x : E) : E :=
  A.U κ s t (A.generator κ s x)

theorem source (A : Path E) (κ t e : ℝ) (x : E) (r : ℝ) :
    HasDerivAt (fun z => A.U κ (t + z*e) t x) (e • (-back A κ (t+r*e) t x)) r := by
  let L := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  have h : HasDerivAt (fun z => t + z*e) e r := by
    simpa only [one_mul] using ((hasDerivAt_id' r).mul_const e).const_add t
  exact HasDerivAt.scomp (g₁:=fun z => A.U κ z t x) r
    (L.hasFDerivAt.comp_hasDerivAt _ (A.U_reverse_derivative κ (t+r*e) t)) h

theorem direction (s t : ℝ) : ∃ e : ℝ, |e| = 1 ∧ s = t + |t-s| * e := by
  rcases le_total t s with h|h
  · exact ⟨1,abs_one,by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring⟩
  · exact ⟨-1,by simp,by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring⟩

theorem stay {s t r e : ℝ} (hs : |s| ≤ a) (ht : |t| ≤ a) (he : |e| = 1)
    (hs' : s = t + |t-s| * e) (hr : r ∈ Ico 0 |t-s|) :
    |t+r*e| ≤ a ∧ |t-(t+r*e)| = r := by
  constructor
  · rw [abs_le] at hs ht ⊢
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h|h
    · rw [h,mul_one] at hs' ⊢
      constructor <;> linarith [hr.1,hr.2]
    · rw [h,mul_neg_one] at hs' ⊢
      constructor <;> linarith [hr.1,hr.2]
  · rw [show t-(t+r*e) = -(r*e) by ring,abs_neg,abs_mul,he,mul_one,abs_of_nonneg hr.1]
#print axioms source
#print axioms direction
#print axioms stay

end Core

end ADM.Quantum.TorusUnitary
