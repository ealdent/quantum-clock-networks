import SplitMixedUniform

/-! # Failure of uniform closure on bounded vacuum profiles at strictly positive lapse -/
noncomputable section
namespace ADM.Split.MixTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Transport
open Dispersion (Axial)
open AxialData
variable {n : ℕ} {L B : Stencil n} {a : Cell n → ℝ}

open KernelMove (D0)
open PointDD (localShift)
open CrossTest (slice layer)
open AxialLie (axisUnit)

theorem channel_eq (h : Dual L B) :
    channel B = mean n (sample n (cs 0) * L (sample n (sn 0))) := by
  change mean n (sample n (sn 0) * B (sample n (cs 0))) = _
  rw [h.adjoint,mul_comm]

theorem point_channel (hn : 20 ≤ n) :
    channel (-D0 n) = Real.sin (mesh n) / mesh n / 2 := by
  rw [channel_eq (point_dual n),D0,Three.diff_sin,if_pos rfl,
    mul_smul_comm,map_smul,smul_eq_mul,mean_eq]
  have hh : ∑ x, (sample n (cs 0) * sample n Three.c) x = count n / 2 := by
    simpa only [Pi.mul_apply,sq,Three.c,sample] using Three.cosine_sq n hn
  rw [hh]
  have hc := (count_pos n).ne'
  field_simp

theorem point_lim : Tendsto (fun n => channel (-D0 n)) atTop (𝓝 (1/2)) := by
  have h := ((Dispersion.centered_limit 1).comp Dispersion.mesh_punctured).div_const 2
  apply h.congr'
  filter_upwards [eventually_ge_atTop 20] with n hn
  simp only [Function.comp_apply,one_mul,point_channel hn]

def signal (n : ℕ) (d : ℝ) (u : R) (e : E) :=
  let z := restrict n (initial u)
  Grid.gram 1 (Semi.Test.D d (Semi.raw [.leaf (localShift e0)] d z)
    (Semi.raw [.leaf e] d z) 1)

theorem signal_eq (n : ℕ) {d : ℝ} (hd : d ≠ 0) (u : R) (e : E) :
    ‖signal n d u e‖ =
    |poisson (generator (D0 n)) (e.grid n) (restrict n (initial u))| := by
  unfold signal
  rw [DisplacedOdd.local_pair _ hd _ _ rfl,Complex.norm_real, Real.norm_eq_abs,KernelMove.local_grid]

/-- No uniform limit on the amplitude-bounded set, even with positive lapse
and at the same fixed translation. -/
theorem quantum_gap (d : ℕ → ℝ) (hd : ∀ n, d n ≠ 0) {c : ℝ} (hc : c < 1/2) :
    ∀ᶠ n in atTop, ∃ u f : R, Admissible u f ∧ Binary (sample n u) ∧
      c < ‖signal n (d n) u (normal f)‖ ∧ c < ‖signal n (d n) u (Laplace.normalEdge f)‖ := by
  filter_upwards [point_lim.eventually (lt_mem_nhds hc)] with n hn
  obtain ⟨u,f,ha,hb,_,hp,hq⟩ := regular (point_dual n)
  refine ⟨u,f,ha,hb,?_⟩
  rw [signal_eq _ (hd n),signal_eq _ (hd n)]
  have h : c < |channel (-D0 n)| := lt_of_lt_of_le hn (le_abs_self _)
  exact ⟨h.trans_le hp,h.trans_le hq⟩

#print axioms channel_eq
#print axioms point_channel
#print axioms point_lim
#print axioms signal_eq
#print axioms quantum_gap

end ADM.Split.MixTest
