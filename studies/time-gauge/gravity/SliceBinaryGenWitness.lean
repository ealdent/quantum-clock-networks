import SliceBinaryGenFlat
import SliceBinaryGenRigidity

/-! # Detecting a difference of spacetime metrics with genuine sampled generators -/
noncomputable section
namespace ADM.Slice.Sample.Binary
open Filter Pair
open scoped ContDiff Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {z : Jet} {f g : Frame}

/-- The affine immersion germ with prescribed event and differential at zero. -/
def inclined (z : Jet) : Surface := fun x => z.1 + z.2 x

theorem inclined_jet (z : Jet) (x : X) : jet (inclined z) x = (z.1 + z.2 x,z.2) := by
  have he : fderiv ℝ (inclined z) x = z.2 := (z.2.hasFDerivAt.const_add z.1).fderiv
  rw [jet,he]
  rfl

theorem inclined_origin (z : Jet) : jet (inclined z) 0 = z := by
  rw [inclined_jet,map_zero,add_zero]

theorem inclined_good (hz : z ∈ f.dom) : Good f site (inclined z) := by
  intro x hx
  obtain rfl : x = 0 := Finset.mem_singleton.mp hx
  have hj : Continuous (jet (inclined z)) := by
    rw [show jet (inclined z) = fun x => (z.1 + z.2 x,z.2) from funext (inclined_jet z)]
    fun_prop
  have he : jet (inclined z) 0 ∈ f.dom := by rwa [inclined_origin]
  filter_upwards [hj.continuousAt.eventually (f.isOpen.eventually_mem he)] with y hy
  exact ⟨(contDiff_const.add z.2.contDiff).contDiffAt,hy⟩

theorem response_coord (hs : ∀ i, response f g z (coord i) = 0) (l : Cov) :
    response f g z l = 0 := by
  have hl : l = ∑ i, l (TorusSpace.axis i) • coord i := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ i, v i • TorusSpace.axis i := by
      ext i
      simp [Finset.sum_apply,TorusSpace.axis]
    conv => lhs; rw [hv]
    simp only [map_sum,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      coord,ContinuousLinearMap.proj_apply,map_smul,smul_eq_mul,mul_comm]
  let R := (1 - ratio f g z) • f.up z + (1 - ratio g f z) • g.up z
  change R l = 0
  rw [hl,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,show R (coord i) = 0 from hs i,smul_zero]

variable (b : Direct.Bundle) (Q : Op E) (r : Bool → ℝ) {h : ℝ}

/-- A specific off-shell coordinate test, using the unit and a positive sine pulse. -/
def Witness (b : Direct.Bundle) (Q : Op E) (r : Bool → ℝ) (h : ℝ) (ψ : E) (z : Jet)
    (i : Fin 3) : Prop :=
  ∃ m : V →L[ℝ] ℝ,
    (anomaly b Q r h (regular_one site) (regular_zero site) (regular_pulse site (i,false))
      (regular_zero site)
      (probe b.patch (inclined z) (x:=0) (by simp [site]) m ψ)).val (inclined z) ≠ 0

theorem witness_at (hh : h ≠ 0) {ψ : E} (hψ : (Q-Q*Q) ψ ≠ 0) (hz : z ∈ b.patch.dom)
    {i : Fin 3} (hi : response (b.chart (r false)) (b.chart (r true)) z (coord i) ≠ 0) :
    Witness b Q r h ψ z i := by
  let u := response (b.chart (r false)) (b.chart (r true)) z (coord i)
  refine ⟨b.patch.g z.1 (z.2 u),?_⟩
  rw [anomaly_probe b r h Q (inclined_good hz),pulse_slope,inclined_origin]
  exact neg_ne_zero.mpr (smul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))
    (smul_ne_zero (Complex.ofReal_ne_zero.mpr (b.patch.pos z hz u hi).ne') hψ))

/-- Keeping the event fixed, arbitrarily small changes of immersion slope suffice.
The fiber vector can be chosen independently of the geometric perturbation. -/
theorem metric_witness (hh : h ≠ 0) {ψ : E} (hψ : (Q-Q*Q) ψ ≠ 0) (hz : z ∈ b.patch.dom)
    (hd : (b.chart (r false)).g z.1 ≠ (b.chart (r true)).g z.1) :
    ∃ᶠ L in 𝓝 z.2, (z.1,L) ∈ b.patch.dom ∧ ∃ i, Witness b Q r h ψ (z.1,L) i := by
  intro hbad
  apply hd
  apply metric_of_response (f:=b.chart (r false)) (g:=b.chart (r true)) (z:=z) hz hz
  have hj : ∀ᶠ L in 𝓝 z.2, (z.1,L) ∈ b.patch.dom :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (b.patch.isOpen.eventually_mem hz)
  filter_upwards [hbad,hj] with L hn hl
  apply response_coord
  intro i
  by_contra hi
  exact hn ⟨hl,i,witness_at b Q r hh hψ hl hi⟩

theorem unsharp_vector (hq : Q-Q*Q ≠ 0) : ∃ ψ : E, (Q-Q*Q) ψ ≠ 0 := by
  by_contra! h
  exact hq (ContinuousLinearMap.ext h)

/-- With genuine metric contrast, a single one of three lapse pairs breaks
the operator bracket identity on a one-site domain. -/
theorem metric_failure (hh : h ≠ 0) (hq : Q-Q*Q ≠ 0) (hz : z ∈ b.patch.dom)
    (hd : (b.chart (r false)).g z.1 ≠ (b.chart (r true)).g z.1) :
    ∃ i : Fin 3,
      let J := gen b (weights Q) r h (regular_one site) (regular_zero site)
      let K := gen b (weights Q) r h (regular_pulse site (i,false)) (regular_zero site)
      J*K-K*J ≠ raised b (weights Q) r h (regular_one site) (regular_zero site)
        (regular_pulse site (i,false)) (regular_zero site) := by
  obtain ⟨ψ,hψ⟩ := unsharp_vector Q hq
  obtain ⟨_,_,i,m,hi⟩ := (metric_witness b Q r hh hψ hz hd).exists
  refine ⟨i,?_⟩
  dsimp only
  intro he
  apply hi
  rw [anomaly,he,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,sub_self]

#print axioms response_coord
#print axioms metric_witness
#print axioms metric_failure
end ADM.Slice.Sample.Binary
