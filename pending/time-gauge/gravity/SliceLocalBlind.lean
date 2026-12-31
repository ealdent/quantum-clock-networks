import SliceConeSplitBase
import SliceMultiWitness

/-! # Detect a metric difference with a reading blind to the normal contrast -/
noncomputable section
namespace ADM.Slice.Local
open Filter Pair
open Sample.Binary (ratio ratio_mul response response_coord metric_of_response coord)
open Cone (timeForm timeForm_normal timeForm_space pull pull_space)
open scoped Topology
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1300000

variable {f g : Frame} {z : Jet} {l : Cov} {F : Bool → Frame}

/-- A nonzero binary response implies a transverse normal difference.
Neither normal is required to be future-pointing. -/
theorem transverse (hf : z ∈ f.dom) (hg : z ∈ g.dom) (hr : response f g z l ≠ 0) :
    timeForm f z (f.n z - g.n z) ≠ 0 := by
  rw [map_sub,timeForm_normal hf]
  change 1 - ratio f g z ≠ 0
  intro he
  have h₁ : ratio f g z = 1 := (sub_eq_zero.mp he).symm
  have h₂ := ratio_mul hf hg
  rw [h₁,one_mul] at h₂
  apply hr
  rw [response,h₁,h₂,sub_self,zero_smul,zero_smul,add_zero]

/-- Any prescribed reading of the tangent space admits an extension
that annihilates the difference of the two unit normals. -/
theorem extend_blind (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (hr : response f g z l ≠ 0) (a : Cov) :
    ∃ m : V →L[ℝ] ℝ, m (f.n z) = m (g.n z) ∧ ∀ x, m (z.2 x) = a x := by
  let v := f.n z - g.n z
  let B := a.comp (pull f z)
  let α := timeForm f z
  let m := B - (B v / α v) • α
  have hn : α v ≠ 0 := transverse hf hg hr
  refine ⟨m, ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [← map_sub]
    change m v = 0
    rw [show m v = B v - (B v / α v) * α v from rfl,div_mul_cancel₀ _ hn,sub_self]
  · intro x
    simp [m,B,α,timeForm_space hf,pull_space hf]

theorem blind_at (hf : z ∈ f.dom) (hg : z ∈ g.dom) (hr : response f g z l ≠ 0) :
    ∃ m : V →L[ℝ] ℝ, m (f.n z) = m (g.n z) ∧
      m (z.2 (response f g z l)) ≠ 0 := by
  let u := response f g z l
  obtain ⟨m,hm,ha⟩ := extend_blind hf hg hr ((f.g z.1 (z.2 u)).comp z.2)
  exact ⟨m,hm,(ha u).trans_ne (f.pos z hf u hr).ne'⟩

/-- At the fixed event, every neighborhood of the given admissible slope
contains a common slope where one of the three pulses detects the mismatch. -/
theorem blind (hz : z ∈ Multi.common F) (hd : (F false).g z.1 ≠ (F true).g z.1) :
    ∃ᶠ L in 𝓝 z.2, (z.1,L) ∈ Multi.common F ∧
      ∃ k : Fin 3, ∃ m : V →L[ℝ] ℝ, m ((F false).n (z.1,L)) = m ((F true).n (z.1,L)) ∧
        m (L (response (F false) (F true) (z.1,L) (coord k))) ≠ 0 := by
  intro hbad
  apply hd
  apply metric_of_response (f:=F false) (g:=F true) (z:=z) (hz false) (hz true)
  have hj : ∀ᶠ L in 𝓝 z.2, (z.1,L) ∈ Multi.common F :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually ((Multi.common_open F).eventually_mem hz)
  filter_upwards [hbad,hj] with L hn hl
  apply response_coord
  intro k
  by_contra hk
  exact hn ⟨hl,k,blind_at (hl false) (hl true) hk⟩

theorem blind_on (hz : z ∈ Multi.common F) (hd : (F false).g z.1 ≠ (F true).g z.1)
    {p : J → Prop} (hp : ∀ᶠ L in 𝓝 z.2, p L) :
    ∃ᶠ L in 𝓝 z.2, p L ∧ (z.1,L) ∈ Multi.common F ∧
      ∃ k : Fin 3, ∃ m : V →L[ℝ] ℝ, m ((F false).n (z.1,L)) = m ((F true).n (z.1,L)) ∧
        m (L (response (F false) (F true) (z.1,L) (coord k))) ≠ 0 := by
  exact ((blind hz hd).and_eventually hp).mono fun _ h => h.symm

#print axioms transverse
#print axioms extend_blind
#print axioms blind_at
#print axioms blind
#print axioms blind_on
end ADM.Slice.Local
