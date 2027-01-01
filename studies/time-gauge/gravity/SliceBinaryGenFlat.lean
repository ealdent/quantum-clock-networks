import SliceBinaryGenScale
import SliceEinsteinMetric

/-! # A fully specified binary experiment on two rescaled flat spacetimes -/
noncomputable section
namespace ADM.Slice.Sample.Binary
open Pair Filter Set
open scoped ContDiff Topology Classical
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {x : X} {A : Surface} {N M : X → ℝ} {B C : X → X}

/-- The Lorentzian metric with diagonal (-1,1,1,1). -/
def minkowski : Metric := fun _ =>
  (∑ i : Fin 3, (Pair.component (some i)).smulRight (Pair.component (some i))) -
    (Pair.component none).smulRight (Pair.component none)

theorem minkowski_apply (p v w : V) :
    minkowski p v w = (∑ i, v.2 i * w.2 i) - v.1*w.1 := by
  simp only [minkowski,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,
    component_space,component_time,smul_eq_mul]

def flat : Frame :=
  Lorentz.frame minkowski univ (1,0) isOpen_univ contDiffOn_const
    (fun p _ v w => by simp only [minkowski_apply,mul_comm])

theorem flat_good (t : ℝ) (S : Finset X) : Good flat S (horizontal t) := by
  intro _ _
  refine Eventually.of_forall fun y => ⟨(horizontal_smooth t).contDiffAt,?_⟩
  apply Lorentz.mem_of_timelike (mem_univ _)
  · intro u hu
    change 0 < minkowski _ (fderiv ℝ (horizontal t) y u) (fderiv ℝ (horizontal t) y u)
    rw [minkowski_apply,horizontal_space]
    simp only [zero_mul,sub_zero]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (u i))
      ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩
  · simp [minkowski_apply]

def demo : Direct.Bundle := conformal flat

def coord (i : Fin 3) : Cov := ContinuousLinearMap.proj i

/-- The positive lapse `2 + sin(xᵢ)` has unit derivative in its axis at zero. -/
theorem pulse_slope (i : Fin 3) : fderiv ℝ (Symbol.pulse (i,false)) 0 = coord i := by
  have he := ((coord i).hasFDerivAt (x:=0)).sin.const_add (2:ℝ)
  simpa only [map_zero,Real.cos_zero,one_smul] using he.fderiv

def site : Finset X := {0}

/-- Explicit test vector, centered at the zero-time surface. -/
def launch (ψ : E) : ↥(domain demo.patch site E) :=
  probe demo.patch (horizontal 0) (x:=0) (by simp [site])
    (flat.g (horizontal 0 0) ((jet (horizontal 0) 0).2 (1:X))) ψ

theorem demo_signal (Q : Op E) (h : ℝ) (ψ : E) :
    (anomaly demo Q ends h (regular_one site) (regular_zero site)
      (regular_pulse site (0,false)) (regular_zero site) (launch ψ)).val (horizontal 0) =
    -((h:ℂ)^2 • (Q-Q*Q) ψ) :=
  conformal_anomaly Q h (flat_good 0 site) (x:=0) (by simp [site]) (regular_pulse site (0,false))
    (1:X) (by rw [pulse_slope]; rfl) ψ

theorem projective (b : Direct.Bundle) (Q : Op E) (r : Bool → ℝ) (h : ℝ)
    (hn : Regular S ℝ N) (hb : Regular S X B) (hm : Regular S ℝ M) (hc : Regular S X C)
    (hq : Q*Q = Q) :
    gen b (weights Q) r h hn hb * gen b (weights Q) r h hm hc -
      gen b (weights Q) r h hm hc * gen b (weights Q) r h hn hb =
      raised b (weights Q) r h hn hb hm hc := by
  apply Sample.hypersurface
  rintro (_|_) (_|_) <;> simp [weights,mul_sub,sub_mul,hq]

/-- Already this one pair of lapses on a one-site test domain distinguishes
every non-idempotent effect from a sharp binary partition. -/
theorem demo_iff (Q : Op E) {h : ℝ} (hh : h ≠ 0) :
    let J := gen demo (weights Q) ends h (regular_one site) (regular_zero site)
    let K := gen demo (weights Q) ends h (regular_pulse site (0,false)) (regular_zero site)
    J * K - K * J =
      raised demo (weights Q) ends h (regular_one site) (regular_zero site)
        (regular_pulse site (0,false)) (regular_zero site) ↔ Q*Q = Q := by
  dsimp only
  constructor
  · intro he
    apply ContinuousLinearMap.ext
    intro ψ
    have ha := demo_signal Q h ψ
    rw [anomaly,he,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,sub_self] at ha
    have hq := (smul_eq_zero.mp (neg_eq_zero.mp ha.symm)).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))
    exact (sub_eq_zero.mp hq).symm
  exact projective _ _ _ _ _ _ _ _

#print axioms flat_good
#print axioms demo_signal
#print axioms projective
#print axioms demo_iff
end ADM.Slice.Sample.Binary
