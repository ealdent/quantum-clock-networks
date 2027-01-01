import GowdyVolumeUVProbe

/-! # Retuning the frequency along any sequence of nearby readings -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}


theorem sample_side (hs : a ∈ closure (S \ {a})) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 a) ∧ (∀ n, B n ∈ S) ∧
      ((∀ n, a < B n) ∨ (∀ n, B n < a)) := by
  have he : S \ {a} = (S ∩ Ioi a) ∪ (S ∩ Iio a) := by
    ext r
    simp only [mem_diff,mem_singleton_iff,mem_union,mem_inter_iff,mem_Ioi,mem_Iio,
      ← and_or_left]
    rw [or_comm, ← ne_iff_lt_or_gt]
  rw [he,closure_union] at hs
  rcases hs with h|h
  · obtain ⟨B,hB,ht⟩ := mem_closure_iff_seq_limit.mp h
    exact ⟨B,ht,fun n => (hB n).1,.inl (fun n => (hB n).2)⟩
  · obtain ⟨B,hB,ht⟩ := mem_closure_iff_seq_limit.mp h
    exact ⟨B,ht,fun n => (hB n).1,.inr (fun n => (hB n).2)⟩

theorem tune {p : ℝ} (hp : 0 < p) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (ht : Tendsto d atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun n => ((m n:ℝ)+1)*d n) atTop (𝓝 p) := by
  let m := fun n => ⌊p/d n⌋₊
  have hf : Tendsto (fun n => p/d n) atTop atTop := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hd⟩)).const_mul_atTop hp
  refine ⟨m,tendsto_nat_floor_atTop.comp hf,?_⟩
  have hu : Tendsto (fun n => p+d n) atTop (𝓝 p) := by simpa using ht.const_add p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · exact fun n => ((div_lt_iff₀ (hd n)).mp (Nat.lt_floor_add_one (p/d n))).le
  · intro n
    have hh : (m n:ℝ) * d n ≤ p :=
      (le_div_iff₀ (hd n)).mp (Nat.floor_le (div_nonneg hp.le (hd n).le))
    simp only [add_mul,one_mul]
    exact add_le_add hh le_rfl

#print axioms sample_side
#print axioms tune

end ADM.Gowdy.VolumeUV.Rigidity
