import TwoProfile

/-! # Enlarging the ADM test algebra to separate geometry and matter -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight Wheeler.Poly Filter
open Half (generator Low leading rayEval actual)
open scoped Topology
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1030000

def Admits (u : Interaction) (a : L) := Half.Allowed bare a ∨ Half.Allowed u a
abbrev Test (u : Interaction) := ↥(domain (Admits u))

variable {u : Interaction} {a b : L}

theorem low (u : Interaction) (ha : Low a) : Admits u a := .inl (.inl ha)
theorem geometry (u : Interaction) (f : R) : Admits u (generator bare f) :=
  .inl (Half.generator_allowed _ _)
theorem matter (u : Interaction) (f : R) : Admits u (generator u f) :=
  .inr (Half.generator_allowed _ _)

theorem Admits.bound (ha : Admits u a) : ∃ d : ℝ, d ≤ 3/4 ∧ d ≠ 0 ∧ Eigen a d :=
  ha.elim Half.Allowed.bound Half.Allowed.bound

theorem Admits.active (ha : Admits u a) : Active a :=
  ha.elim Half.Allowed.active Half.Allowed.active

theorem Admits.cross (ha : Admits u a) (hb : Admits u b) (N : R) :
    Low (Half.halfGamma N a b) := by
  obtain ⟨c,hc,_,e⟩ := ha.bound
  obtain ⟨d,hd,_,g⟩ := hb.bound
  exact ⟨_,by linarith,Half.gamma_weight e g N⟩

theorem lead_limit (ha : Admits u a) (z : Q) :
    Tendsto (fun s => rayEval z s a) atTop (𝓝 (leading z a)) :=
  ha.elim (fun h => Half.lead_limit h z) (fun h => Half.lead_limit h z)

theorem lead_poly {p : Poly L} (hp : Uses (Admits u) p) (z : Q) :
    Tendsto (fun s => ev (rayEval z s) p) atTop (𝓝 (ev (leading z) p)) := by
  induction p with
  | lit => exact tendsto_const_nhds
  | atom => exact lead_limit hp z
  | add _ _ ih ik => exact (ih hp.1).add (ik hp.2)
  | mul _ _ ih ik => exact (ih hp.1).mul (ik hp.2)

theorem consistent (u : Interaction) (z : Q) : Consistent (Admits u) (leading z) := by
  intro p q hp hq e
  refine tendsto_nhds_unique (lead_poly hp z) ((lead_poly hq z).congr' ?_)
  filter_upwards with s
  let t := Poly.add q (.mul (.lit (-1)) p)
  have ht : Uses Active t := ⟨hq.weaken fun _ h => h.active,trivial,hp.weaken fun _ h => h.active⟩
  have r : ∀ x, ev (region.calculus.value x) t = 0 := by intro x; simp [t,e x]
  have h := zero_scaled Half.count_relation t ht r (rescale s z) (Real.exp (-(3/4)*s))
  change ev (rayEval z s) t = 0 at h
  simpa [t,← sub_eq_add_neg,sub_eq_zero] using h

theorem lead_actual {v : Interaction} {f : R}
    (e : ofLabel a = ofLabel (generator v f)) (z : Q) :
    leading z a = avg (f * actual v z) := by
  have ha : Eigen a (3/4) := by
    unfold Eigen
    rw [e]
    exact Half.generator_weight v f
  rw [Half.leading_top ha,← ofLabel_eval,e,ofLabel_eval]
  exact Complex.ofReal_injective (Half.actual_eval v f z)

#print axioms Admits.cross
#print axioms consistent
#print axioms lead_actual
end ADM.Quantum.Two
