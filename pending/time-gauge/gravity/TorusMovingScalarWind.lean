import TorusMovingScalarShift

/-! # Moving the actual wind at fixed displacement

The strong estimate for the shift has no weak-energy assumption and
requires no condition on the charge or the scale at either endpoint.
-/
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


theorem wind_jet_lip (b : Gauge u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s),
      (∀ x k, |eval x ((wind b p.1 - wind b p.2) k)| ≤ K*‖p.1-p.2‖) ∧
      ∀ x r k, |eval x (chart.d r ((wind b p.1 - wind b p.2) k))| ≤ K*‖p.1-p.2‖ := by
  let T : Duo → Tensor R := fun p k _ => wind b p.2 k
  obtain ⟨K,hK,h⟩ := Scalar.tensor_lipschitz (T:=T)
    (fun k _ => Joint.right (joint_wind b k))
  let F : Input × Input → Duo × Duo := fun p => ((center s,p.1),(center s,p.2))
  have ht : Tendsto F (𝓝 (center s,center s)) (𝓝 (diagonal s,diagonal s)) :=
    (show Continuous F by unfold F; fun_prop).tendsto _
  refine ⟨K,hK,?_⟩
  filter_upwards [ht.eventually h] with p hp
  have hn : ‖(F p).1 - (F p).2‖ = ‖p.1 - p.2‖ := by
    rw [Prod.norm_def]
    change max ‖center s - center s‖ ‖p.1-p.2‖ = _
    rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  rw [hn] at hp
  exact ⟨fun x k => hp.1 x k 0,fun x r k => hp.2 x r k 0⟩

theorem wind_secant (b : Gauge u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      displacement p.1.1 p.1.2 = displacement p.2.1 p.2.2 →
      |avg (pair (momentum u p.1.1 p.1.2) (lie chart (wind b p.1.2) (displacement p.1.1 p.1.2))) -
        avg (pair (momentum u p.2.1 p.2.2) (lie chart (wind b p.2.2) (displacement p.2.1 p.2.2)))| ≤
      K*(M (momentum u p.1.1 p.1.2 - momentum u p.2.1 p.2.2) +
        ‖p.1.2-p.2.2‖ * M (momentum u p.2.1 p.2.2))*H1 (displacement p.2.1 p.2.2) := by
  obtain ⟨C,hC,h⟩ := wind_jet_lip b
  let o := (diagonal s,diagonal s)
  have ht : Tendsto (fun p : Duo × Duo => (p.1.2,p.2.2)) (𝓝 o) (𝓝 (center s,center s)) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.prodMk_nhds
      (continuous_snd.comp continuous_snd).continuousAt.tendsto
  refine ⟨81*(1+C),by positivity,?_⟩
  filter_upwards [ht.eventually h,((continuous_snd.comp continuous_fst).tendsto o).eventually
    (wind_jet_small b one_pos)] with p hp hv hx
  rw [hx]
  refine (shift_secant hv.1 hv.2 hp.1 hp.2 _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Rho.h1 _)
  have hb := M_nonneg (momentum u p.1.1 p.1.2 - momentum u p.2.1 p.2.2)
  have hz := mul_nonneg (norm_nonneg (p.1.2-p.2.2)) (M_nonneg (momentum u p.2.1 p.2.2))
  linarith only [hz,mul_nonneg hC.le hb]

#print axioms wind_jet_lip
#print axioms wind_secant

end ADM.Quantum.Motion.Moving
