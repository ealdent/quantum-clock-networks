import TorusSpacetimeCanonical
import TorusSpacetimeFrame

/-! # Normal and spatial derivative existence for every connection coefficient -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


def Regular (f : Leaf) (x : Field) := ∃ v, Normal f x v

namespace Regular
variable {x y : Field} {f : Leaf}

theorem of_jet (f : Leaf) {v : R} (h : JetVariation x v) : Regular f x := by
  refine ⟨f.U*(v - chart.dir f.X (x 0)),?_⟩
  unfold Normal
  rw [f.cancel,sub_add_cancel]
  exact h

theorem at_jet (h : Regular f x) : Normal f x (nD f x) := by
  obtain ⟨v,hv⟩ := h
  rw [hv.read]
  exact hv

theorem add (hx : Regular f x) (hy : Regular f y) :
    Regular f (fun t => x t + y t) :=
  ⟨_,hx.at_jet.add hy.at_jet⟩

theorem mul (hx : Regular f x) (hy : Regular f y) :
    Regular f (fun t => x t * y t) :=
  ⟨_,hx.at_jet.mul hy.at_jet⟩

theorem spatial (hx : Regular f x) (i : I) :
    Regular f (fun t => chart.d i (x t)) :=
  ⟨_,hx.at_jet.spatial i⟩

theorem sum {v : I → Field} (h : ∀ i, Regular f (v i)) :
    Regular f (fun t => ∑ i, v i t) :=
  ⟨_,Normal.sum (fun i => (h i).at_jet)⟩

theorem sum_read {v : I → Field} (h : ∀ i, Regular f (v i)) :
    nD f (fun t => ∑ i, v i t) = ∑ i, nD f (v i) :=
  (Normal.sum (fun i => (h i).at_jet)).read

theorem of_smooth (f : Leaf) (h : ∀ p : Point, ContDiffAt ℝ ∞
    (fun y : ℝ × Point => eval y.2 (x y.1)) (0,p)) : Regular f x := by
  obtain ⟨v,hv⟩ := exists_jetVariation_of_contDiffAt x h
  exact of_jet f hv

theorem eval_nD (h : Regular f x) (p : Point) :
    eval p (nD f x) = eval p f.U * (deriv (fun t => eval p (x t)) 0 -
      eval p (chart.dir f.X (x 0))) := by
  rw [(h.at_jet.at_point p).deriv,← map_sub,add_sub_cancel_right,← map_mul,f.cancel']

end Regular

variable {s c : ℝ} {u : Atlas s c} {d : State} {b : Gauge u}
  {γ : ℝ → State} {τ : ℝ}
open TorusMetric Homogeneous

open TorusModuli.Hamilton.Force (local_jet)
open Wheeler

theorem recenter (x : Field) (f : Leaf)
    (h : ∀ p : Point, ContDiffAt ℝ ∞
      (fun y : ℝ × Point => eval y.2 (x y.1)) (τ,p)) :
    Regular f (fun t => x (τ+t)) := by
  refine Regular.of_smooth _ ?_
  intro p
  let l := fun y : ℝ × Point => (τ+y.1,y.2)
  have he : ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (x y.1)) (l (0,p)) := by
    simpa only [l,add_zero] using h p
  exact he.comp (0,p) (show ContDiffAt ℝ ∞ l (0,p) by unfold l; fun_prop)

private theorem nonlocal_parts {z : ℝ → Q} {V : Tensor R}
    (hq : EinsteinKinetic.MatJet (fun t => (g (z t)).q) V) (f : Leaf) :
    (∀ i j, Regular f (fun t => (g (z t)).b i j)) ∧
    (∀ i j k, Regular f (fun t => (g (z t)).G i j k)) := by
  constructor
  · intro i j
    have he := local_jet (u := z) hq (metric.b i j)
    simp only [read_b] at he
    exact Regular.of_jet _ he
  · intro i j k
    have he := local_jet (u := z) hq (metric.G i j k)
    simp only [read_G] at he
    exact Regular.of_jet _ he

theorem gamma_regular (h : ADMAt b γ τ) (k i j : Axis) :
    Regular (path b γ τ 0) (fun t => (path b γ τ t).gamma k i j) := by
  let F := path b γ τ
  let z := fun t => u.z (γ (τ+t))
  obtain ⟨hb,hG⟩ := nonlocal_parts (z := z) (metric_jet h) (F 0)
  have hN : Regular (F 0) (fun t => (F t).N) :=
    recenter (fun t => b.N (γ t)) _ h.regular.lapse
  have hX (i) : Regular (F 0) (fun t => (F t).X i) :=
    recenter (fun t => b.shift (γ t) i) _ (h.regular.shift i)
  have hU : Regular (F 0) (fun t => (F t).U) := by
    refine recenter (τ := τ) (fun t => (leaf b (γ t)).U) _ (fun p => ?_)
    exact (h.regular.lapse p).inv (right_ne_zero_of_mul (h.oriented p).ne)
  have ha (i) : Regular (F 0) (fun t => (F t).a i) := hU.mul (hN.spatial i)
  have hJ (i j) : Regular (F 0) (fun t => (F t).J i j) := hU.mul ((hX j).spatial i)
  have hA (i j) : Regular (F 0) (fun t => (F t).A i j) := ⟨_,(evolution h).shape i j⟩
  have hK (i j) : Regular (F 0) (fun t => (F t).K i j) := ⟨_,(evolution h).extrinsic i j⟩
  have h0 : Regular (F 0) (fun _ => 0) := Regular.of_jet _ (JetVariation.const _)
  cases k <;> cases i <;> cases j
  · exact h0
  · exact ha _
  · exact h0
  · exact hK _ _
  · rename_i k
    exact Regular.sum (v := fun l t => (g (z t)).b k l * (F t).a l)
      (fun l => (hb k l).mul (ha l))
  · rename_i k j
    exact (hA k j).add (hJ j k)
  · rename_i k i
    exact hA k i
  · rename_i k i j
    exact hG k i j

#print axioms gamma_regular
#print axioms Regular.eval_nD

end ADM.Quantum.TorusAtlas.Spacetime
