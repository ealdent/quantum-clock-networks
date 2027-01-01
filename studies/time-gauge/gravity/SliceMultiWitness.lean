import SliceMultiProbe
import SliceBinaryGenWitness

/-! # Detection of a difference between independent spacetime metrics -/
noncomputable section
namespace ADM.Slice.Multi
open Pair Sample Filter
open Sample.Binary (response coord pulse_slope probe inclined inclined_origin inclined_good
  site weights unsharp_vector metric_of_response response_coord)
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (F : Bool → Frame) (i₀ : Bool) (Q : Op E) {h : ℝ} {z : Jet}

/-- A specific off-shell coordinate test, using the unit and a positive sine pulse. -/
def Witness (F : Bool → Frame) (i₀ : Bool) (Q : Op E) (h : ℝ) (ψ : E) (z : Jet)
    (i : Fin 3) : Prop :=
  ∃ m : V →L[ℝ] ℝ,
    (anomaly F i₀ Q h (regular_one site) (regular_zero site) (regular_pulse site (i,false))
      (regular_zero site)
      (probe (chart F i₀) (inclined z) (x:=0) (by simp [site]) m ψ)).val (inclined z) ≠ 0

theorem witness_at (hh : h ≠ 0) {ψ : E} (hψ : (Q-Q*Q) ψ ≠ 0) (hz : z ∈ common F)
    {i : Fin 3} (hi : response (F false) (F true) z (coord i) ≠ 0) :
    Witness F i₀ Q h ψ z i := by
  let u := response (F false) (F true) z (coord i)
  refine ⟨(chart F i₀).g z.1 (z.2 u),?_⟩
  rw [anomaly_probe F i₀ h Q (inclined_good (f:=chart F i₀) hz),pulse_slope,inclined_origin]
  exact neg_ne_zero.mpr (smul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))
    (smul_ne_zero (Complex.ofReal_ne_zero.mpr ((chart F i₀).pos z hz u hi).ne') hψ))

/-- Keeping the event fixed, arbitrarily small changes of immersion slope suffice.
The fiber vector can be chosen independently of the geometric perturbation. -/
theorem metric_witness (hh : h ≠ 0) {ψ : E} (hψ : (Q-Q*Q) ψ ≠ 0) (hz : z ∈ common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1) :
    ∃ᶠ L in 𝓝 z.2, (z.1,L) ∈ common F ∧ ∃ i, Witness F i₀ Q h ψ (z.1,L) i := by
  intro hbad
  apply hd
  apply metric_of_response (f:=F false) (g:=F true) (z:=z) (hz false) (hz true)
  have hj : ∀ᶠ L in 𝓝 z.2, (z.1,L) ∈ common F :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually ((chart F i₀).isOpen.eventually_mem hz)
  filter_upwards [hbad,hj] with L hn hl
  apply response_coord
  intro i
  by_contra hi
  exact hn ⟨hl,i,witness_at F i₀ Q hh hψ hl hi⟩

/-- With genuine metric contrast, a single one of three lapse pairs breaks
the operator bracket identity on a one-site domain. -/
theorem metric_failure (hh : h ≠ 0) (hq : Q-Q*Q ≠ 0) (hz : z ∈ common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1) :
    ∃ i : Fin 3,
      let J := gen F i₀ (weights Q) h (regular_one site) (regular_zero site)
      let K := gen F i₀ (weights Q) h (regular_pulse site (i,false)) (regular_zero site)
      J*K-K*J ≠ raised F i₀ (weights Q) h (regular_one site) (regular_zero site)
        (regular_pulse site (i,false)) (regular_zero site) := by
  obtain ⟨ψ,hψ⟩ := unsharp_vector Q hq
  obtain ⟨_,_,i,m,hi⟩ := (metric_witness F i₀ Q hh hψ hz hd).exists
  refine ⟨i,?_⟩
  dsimp only
  intro he
  apply hi
  rw [anomaly,he,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,sub_self]

#print axioms metric_witness
#print axioms metric_failure
end ADM.Slice.Multi
