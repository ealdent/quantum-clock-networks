import SplitConfLimit
import SplitFlatLower
import SplitFlatExit

/-! # A separated two-particle response at arbitrary raw and conformal data -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

variable {n : ℕ}

/-- The actual Wick operator with the same fluctuation width in both fields. -/
def displaced (f : R) (z : Raw n) (d : ℝ) : Repeat.End :=
  (grid n (normal f)).wick (Semi.displaced (Fock n) z d)

/-- Only the symmetric metric is prescribed. -/
def AtMetric (w : R) (z : Raw n) : Prop :=
  ∀ s : Cell n, MetricScale s z (diagStep n) (sample n w s)

theorem atMetric_conformal (w : R) (p : Cell n → Tensor ℝ) :
    AtMetric w (conformal (sample n w) p) :=
  conformal_scale _ _

def column (w f : R) (p : Cell n → Tensor ℝ) (d : ℝ) : Repeat.State :=
  displaced f (conformal (sample n w) p) d 1

def signal (w f : R) (x : Cell n) : ℝ :=
  sample n f (walk x 1) * sample n w (walk x 1)^6 +
  sample n f (walk x 2) * sample n w (walk x 2)^6

/-- The Ward identity extracts the exact mixed derivative for any raw
background, with no sign, symmetry or constraint conditions. -/
theorem packet_mixed (hn : 20 ≤ n) (f : R) (z : Raw n) (d : ℝ) (x : Cell n) :
    Grid.gram (packet x) (displaced f z d 1) =
      ((((d * count n)^2 / 4) *
        (traced (pulse (jump x)) (traced (pulse x) (grid n (normal f)))).eval z : ℝ) : ℂ) := by
  rw [packet_read, displaced]
  have h := double_ward f z d x (jump x) (different hn x)
  dsimp only at h
  rw [vary_displaced, map_smul, vary_displaced, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, vac_displaced] at h
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  rw [← h]
  push_cast
  ring

theorem packet_response (hn : 20 ≤ n) {w : R} {z : Raw n} (hz : AtMetric w z)
    (f : R) (d : ℝ) (x : Cell n) :
    Grid.gram (packet x) (displaced f z d 1) =
      ((Real.sqrt (count n) * (prefactor * cost n d) / 2 * signal w f x : ℝ) : ℂ) := by
  rw [packet_mixed hn, conformal_mixed_eval hn f x z (sample n w) hz, ← response_scale]
  apply congrArg Complex.ofReal
  unfold signal
  have hc := count_pos n
  have hm := mesh_pos n
  field_simp
  ring

/-- Hilbert-space counterterms that the packet family does not detect. -/
def Silent (n : ℕ) (b : Finite.Space) : Prop :=
  ∀ x : Cell n, ⟪Finite.embed (packet x), b⟫_ℂ = 0

theorem silent_of_gram {b : Repeat.State}
    (h : ∀ x : Cell n, Grid.gram (packet x) b = 0) : Silent n (Finite.embed b) :=
  fun x => (Finite.realizes.inner _ _).trans (h x)

theorem silent_scalar (hn : 20 ≤ n) (c : ℂ) : Silent n (Finite.embed (c • (1 : Repeat.State))) :=
  silent_of_gram (fun x => by rw [Grid.gram_smul_right, packet_vacuum hn, mul_zero])

theorem silent_zero (n : ℕ) : Silent n 0 := fun _ => inner_zero_right _

#print axioms displaced
#print axioms AtMetric
#print axioms atMetric_conformal
#print axioms column
#print axioms signal
#print axioms packet_mixed
#print axioms packet_response
#print axioms Silent
#print axioms silent_of_gram
#print axioms silent_scalar
#print axioms silent_zero

end ADM.Split.FlatPair.Conformal
