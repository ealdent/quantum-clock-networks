import ExpandingCore
import ShapeCovariance

/-! # Differentiating a conditional packet along a genuine change of geometry -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology InnerProductSpace
open HalfFock (embed Unitary Space P)
open HalfFock.Oscillator.Profile (state packet Tangent Positive rate rate_zero onCore)
open HalfFock.Oscillator (generator)
namespace Moving

theorem joint_continuity {U : ℝ → Unitary} {F : ℝ → Space}
    (h : ∀ ψ : Space, ContinuousAt (fun t => U t ψ) 0) (k : ContinuousAt F 0) :
    ContinuousAt (fun t => U t (F t)) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp k.tendsto _ he,
    Metric.tendsto_nhds.mp (h (F 0)).tendsto _ he] with t a b
  have u := dist_triangle (U t (F t)) (U t (F 0)) (U 0 (F 0))
  rw [(U t).isometry.dist_eq] at u
  exact u.trans_lt (by linarith)

theorem differentiate {U : ℝ → Unitary} {F : ℝ → P} {v : Space} {p : P}
    (h : ∀ ψ, ContinuousAt (fun t => U t ψ) 0) (k : Tangent F p)
    (d : HasDerivAt (fun t => U t (embed (F 0))) v 0) :
    HasDerivAt (fun t => U t (embed (F t))) (v + U 0 (embed p)) 0 := by
  obtain ⟨V,b,rfl,e⟩ := k.expansion
  have g := joint_continuity h b.strong
  have a : HasDerivAt (fun t : ℝ => (t:ℂ) • U t (embed (V t))) (U 0 (embed (V 0))) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (tendsto_nhdsWithin_of_tendsto_nhds g.tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add,Complex.ofReal_zero,zero_smul,sub_zero,Complex.coe_smul,
      inv_smul_smul₀ (show t ≠ 0 from ht)]
  convert d.add a using 1
  funext t
  simp only [Pi.add_apply]
  rw [e t,map_add,map_smul,map_add,map_smul]

theorem field_tangent {F : ℝ → R} {f : R} (h : Variation F f) :
    Tangent (fun t => HalfFock.field (F t)) (HalfFock.field f) := by
  simpa only [HalfFock.Axis.rise_apply,HalfFock.d_one,mul_one,sub_zero,map_zero,add_zero]
    using (Tangent.constant 1).up h

theorem packet_tangent (m c : ℝ) {F G : ℝ → R} {f g : R} (h : Variation F f)
    (k : Variation G g) (e : Positive (F 0)) (d : Positive (G 0)) :
    HasDerivAt (fun t => packet m c (F t) (G t))
      ((-Complex.I / (c:ℂ)) • embed (generator m (HalfFock.Oscillator.Profile.rate g (G 0) - HalfFock.Oscillator.Profile.rate f (F 0))
        (onCore m c (F 0) (G 0) (1 + HalfFock.field (F 0)))) +
        state m c (F 0) (G 0) (embed (HalfFock.field f))) 0 := by
  have v := (Tangent.constant 1).add (field_tangent h)
  rw [zero_add] at v
  simp only [HalfFock.Oscillator.Profile.packet_state]
  exact differentiate (U := fun t => state m c (F t) (G t))
    (HalfFock.Oscillator.Profile.state_strong_pair m c h k e d) v
    (HalfFock.Oscillator.Profile.state_pair_derivative m c h k e d _)

#print axioms joint_continuity
#print axioms differentiate
#print axioms field_tangent
#print axioms packet_tangent
end Moving

end ADM.Quantum.Response
