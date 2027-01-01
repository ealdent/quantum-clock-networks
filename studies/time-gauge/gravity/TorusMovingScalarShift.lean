import TorusMovingScalarPrincipal
import TorusMovingShift

/-! # Spatial shift estimate on the actual same-scale atlas -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid scalar_polar)
open TorusLapse (Cap)
open TorusStaticKin (reduce)
open LatticeChart (scalarEq)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c ε η δ C K A : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {Y : Vec R} {f : R}

theorem scalar_shift (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 →
      ∀ (f : R) {Y : Vec R} {δ : ℝ}, (∀ x k, |eval x (Y k)| ≤ δ) →
        (∀ x r k, |eval x (chart.d r (Y k))| ≤ δ) →
      |avg (pair (momentum u p.1 p.2) (lie chart Y (displacement p.1 p.2)))| ≤
        K*δ*(W (grad chart f) +
          M (reduce (g (u.core p.2)).b (momentum u p.1 p.2) f) +
          H1 (displacement p.1 p.2))^2 := by
  obtain ⟨C,hC,hρ⟩ := Scalar.principal_near u
  obtain ⟨D,hD,hj⟩ := Scalar.tensor_bounded (T:=fun p => (g (u.core p.2)).b)
    (fun i j => Joint.right (joint_b u i j))
  obtain ⟨A,hA,ha⟩ := Scalar.tensor_bounded (T:=fun p => Scalar.principalA u p.1 p.2)
    (Scalar.joint_principalA u)
  let K := 1+C+D+A
  have hk : 1 ≤ K := by unfold K; linarith
  have hd : D ≤ K := by unfold K; linarith
  have ht : A ≤ K := by unfold K; linarith
  have hc : C ≤ K := by unfold K; linarith
  refine ⟨32768*K^3,by unfold K; positivity,?_⟩
  filter_upwards [hρ,hj,ha] with p hp hi hv hr f Y δ hy dy
  exact shift_reduce (z:=u.core p.2) (A:=Scalar.principalA u p.1 p.2) hk
    (fun x => (hi.1 x).le hd) (fun x r => (hi.2 x r).le hd)
    (fun x => (hv.1 x).le ht) (fun x r => (hv.2 x r).le ht) hy dy
    ((hp hr).trans (mul_le_mul_of_nonneg_right hc (Shift.size _))) f

theorem wind_jet_small (b : Gauge u) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (center s), (∀ x k, |eval x (wind b z k)| ≤ ε) ∧
      ∀ x r k, |eval x (chart.d r (wind b z k))| ≤ ε := by
  have h k := field_small (joint_wind b k) (by simp [wind_center]) he
  have hd k r := field_small ((joint_wind b k).d r) (by simp [wind_center]) he
  filter_upwards [eventually_all.mpr h,
    eventually_all.mpr fun k => eventually_all.mpr (hd k)] with z hz hv
  exact ⟨fun x k => hz k x,fun x r k => hv k r x⟩

/-- The actual wind multiplying the momentum in the moving comparison can
be made arbitrarily small on a neighborhood independent of f. -/
theorem wind_remainder (b : Gauge u) (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 → ∀ f : R,
      |avg (pair (momentum u p.1 p.2) (lie chart (wind b p.2) (displacement p.1 p.2)))| ≤
        ε*(W (grad chart f) +
          M (reduce (g (u.core p.2)).b (momentum u p.1 p.2) f) +
          H1 (displacement p.1 p.2))^2 := by
  obtain ⟨K,hK,h⟩ := scalar_shift u
  filter_upwards [h,(continuous_snd.tendsto (diagonal s)).eventually
    (wind_jet_small b (by positivity : 0 < ε/K))] with p hp hw hr f
  simpa only [mul_div_cancel₀ ε hK.ne'] using hp hr f hw.1 hw.2

#print axioms scalar_shift
#print axioms wind_jet_small
#print axioms wind_remainder

end ADM.Quantum.Motion.Moving
