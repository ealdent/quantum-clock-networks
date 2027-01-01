import SliceAccuracyRows
import SliceConeAngle

/-! # A linear functional of exact physical tilt rows recovers the variance -/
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

/-- The coefficient for the contracted equation at physical tilt t. -/
def lawRow (S : Finset ι) (r a b : ι → ℝ) (t : ℝ) : Row ι :=
  coeff S (freq r a b t) (fun i => symbol r a b t i / freq r a b t i)
    (symbol r a b t)

def LocalControl (B : Submodule ℝ (Row ι)) (S : Finset ι) (r a b : ι → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), lawRow S r a b t ∈ B

variable {B : Submodule ℝ (Row ι)} {M : ℝ}

omit [Fintype ι] in
theorem LocalControl.reflect (h : LocalControl B S r a b) :
    LocalControl B S r (fun i => -b i) (fun i => -a i) := by
  have hc : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).neg
  filter_upwards [hc.eventually h] with t ht
  have hq (i : ι) : quad (-b i) (-a i) t = quad (a i) (b i) (-t) := by
    unfold quad
    ring
  have hf : freq r (fun i => -b i) (fun i => -a i) t = freq r a b (-t) := by
    funext i
    simp only [freq,hq]
  have hd : symbol r (fun i => -b i) (fun i => -a i) t = symbol r a b (-t) := by
    funext i
    simp only [symbol,hq,neg_sub_neg]
  unfold lawRow
  rw [hf,hd]
  exact ht


theorem LocalControl.regular (h : LocalControl B S r a b) (hr : ∀ i, r i ≠ 0) (M : ℝ) :
    ∀ᶠ s in 𝓝 (1:ℝ), regularRow S r a b M s ∈ B := by
  filter_upwards [(angle_tendsto M).eventually h,den_near M,
    eventually_all.mpr (fun i => at_angle M r a b i (hr i))] with s he hd hs
  have e : regularRow S r a b M s =
      (s^3 / shiftDen M s ^ 2) • lawRow S r a b (angle M s) := by
    funext ⟨i,j⟩
    change masked S (speedU r a b M s) i * masked S (speedV r a b M s) j -
      masked S (speedW r a b M s) j = _ * _
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [masked,hi,hj,lawRow,coeff,(hs i).1,(hs j).2.1,(hs j).2.2]
    field_simp
  rw [e]
  exact B.smul_mem _ he

theorem LocalControl.spread (h : LocalControl B S r a b) (hr : ∀ i, r i ≠ 0)
    (ha : ∀ i ∈ S, a i ≤ M) (hb : ∀ i ∈ S, b i < a i) :
    spreadRow S (reading r a b M) ∈ B :=
  endpoint (analytic_row r ha hb) (deriv_row r ha hb) (h.regular hr M)
#print axioms LocalControl.reflect
#print axioms LocalControl.regular
#print axioms LocalControl.spread

end Accuracy

end ADM.Slice
