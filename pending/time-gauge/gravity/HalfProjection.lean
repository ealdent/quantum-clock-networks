import HalfDomain
import WeightProjectionCount

/-! # The leading half-density is a quotient of functions, independently of presentation

The common rescaling of individual integrated labels is justified by
locality. The limit rescales every factor as well as the metric. -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight Wheeler.Poly Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1000000

theorem count_relation (p : Poly L) (hp : Uses Active p)
    (h : ∀ z, ev (region.calculus.value z) p = 0) (z : Q) :
    ev (region.calculus.value z) (Poly.delta id p) = 0 := by
  have e : Poly.delta id p = Poly.delta counted p := by
    clear h
    induction p with
    | lit => rfl
    | atom a =>
      have d : Active a := hp
      simp [Poly.delta,counted,if_pos d]
    | add _ _ ih ik | mul _ _ ih ik =>
      simp only [delta_add,delta_mul,ih hp.1,ik hp.2]
  rw [e]
  exact counted_preserves p (hp.weaken fun _ ha => ⟨_,ha.choose_spec.2⟩) h z

def rayEval (z : Q) (s : ℝ) (a : L) :=
  Real.exp (-(3/4)*s) * region.calculus.value (rescale s z) a

def leading (z : Q) (a : L) := limUnder atTop (fun s => rayEval z s a)

theorem scaled_ok (v : Interaction) (z : Q) (s : ℝ) :
    Consistent (Allowed v) (rayEval z s) := by
  intro p q hp hq e
  let t := Poly.add p (.mul (.lit (-1)) q)
  have ht : Uses Active t := ⟨hp.weaken fun _ h => h.active,trivial,hq.weaken fun _ h => h.active⟩
  have r : ∀ x, ev (region.calculus.value x) t = 0 := by
    intro x
    simp [t,e x]
  have h := zero_scaled count_relation t ht r (rescale s z) (Real.exp (-(3/4)*s))
  change ev (rayEval z s) t = 0 at h
  simpa [t,← sub_eq_add_neg,sub_eq_zero] using h

theorem scaled_weight {a : L} {d : ℝ} (e : Eigen a d) (z : Q) (s : ℝ) :
    rayEval z s a = Real.exp ((d-3/4)*s) * region.calculus.value z a := by
  have k : region.calculus.value (rescale s z) a =
      Real.exp (d*s) * region.calculus.value z a := finite_weight s z e
  rw [rayEval,k,← mul_assoc,← Real.exp_add]
  ring_nf

theorem low_limit {a : L} (h : Low a) (z : Q) :
    Tendsto (fun s => rayEval z s a) atTop (𝓝 0) := by
  obtain ⟨d,hd,e⟩ := h
  simp_rw [scaled_weight e]
  simpa only [zero_mul] using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show d-3/4 < 0 by linarith))).mul_const
    (region.calculus.value z a)

theorem top_limit {a : L} (h : Eigen a (3/4)) (z : Q) :
    Tendsto (fun s => rayEval z s a) atTop (𝓝 (region.calculus.value z a)) := by
  simp_rw [scaled_weight h,sub_self,zero_mul,Real.exp_zero,one_mul]
  exact tendsto_const_nhds

theorem leading_low {a : L} (h : Low a) (z : Q) : leading z a = 0 :=
  (low_limit h z).limUnder_eq

theorem leading_top {a : L} (h : Eigen a (3/4)) (z : Q) :
    leading z a = region.calculus.value z a := (top_limit h z).limUnder_eq

theorem lead_limit {v : Interaction} {a : L} (h : Allowed v a) (z : Q) :
    Tendsto (fun s => rayEval z s a) atTop (𝓝 (leading z a)) := by
  rcases h with hl | ⟨f,e⟩
  · rw [leading_low hl]
    exact low_limit hl z
  · have hw : Eigen a (3/4) := by
      unfold Eigen
      rw [e]
      exact generator_weight v f
    rw [leading_top hw]
    exact top_limit hw z

theorem leading_poly {v : Interaction} {p : Poly L} (hp : Uses (Allowed v) p) (z : Q) :
    Tendsto (fun s => ev (rayEval z s) p) atTop (𝓝 (ev (leading z) p)) := by
  induction p with
  | lit => exact tendsto_const_nhds
  | atom => exact lead_limit hp z
  | add _ _ ih ik => exact (ih hp.1).add (ik hp.2)
  | mul _ _ ih ik => exact (ih hp.1).mul (ik hp.2)

theorem leading_ok (v : Interaction) (z : Q) : Consistent (Allowed v) (leading z) := by
  intro p q hp hq e
  refine tendsto_nhds_unique (leading_poly hp z) ((leading_poly hq z).congr' ?_)
  exact Eventually.of_forall fun s => (scaled_ok v z s hp hq e).symm

#print axioms count_relation
#print axioms scaled_ok
#print axioms leading_low
#print axioms leading_top
#print axioms leading_ok
end ADM.Quantum.Half
