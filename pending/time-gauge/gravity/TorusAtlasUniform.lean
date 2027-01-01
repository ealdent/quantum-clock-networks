import TorusAtlasDerivatives

/-! # Locally uniform convergence of all Fréchet derivatives
On the infinite-dimensional parameter space this means uniform on every
compact subset of the common domain, with operator norm in the derivative.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

section
variable {A E F : Type} [TopologicalSpace A] [TopologicalSpace E]
  [PseudoMetricSpace F] {a : A} {l : Finset Site → A} {K : Set E}

def UniformOn (K : Set E) (G : Finset Site → E → F) (g : E → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ S in atTop, ∀ x ∈ K, dist (G S x) (g x) < ε

theorem uniform_on (hK : IsCompact K) {G : A × E → F}
    (hg : ∀ x ∈ K, ContinuousAt G (a,x)) (hl : Tendsto l atTop (𝓝 a)) :
    UniformOn K (fun S x => G (l S,x)) (fun x => G (a,x)) := by
  intro ε hε
  let V : Set (A × E) := {p | dist (G p) (G (a,p.2)) < ε}
  have hsub : ({a}:Set A) ×ˢ K ⊆ interior V := by
    rintro ⟨b,x⟩ ⟨(e : b = a),hx⟩
    subst b
    apply mem_interior_iff_mem_nhds.mpr
    have h := hg x hx
    have hs : ContinuousAt (fun z : A × E => (a,z.2)) (a,x) := continuousAt_const.prodMk continuousAt_snd
    have he : ContinuousAt (fun z : A × E => G (a,z.2)) (a,x) := h.tendsto.comp hs.tendsto
    exact (h.dist he).eventually (gt_mem_nhds (show dist (G (a,x)) (G (a,x)) < ε by simpa))
  obtain ⟨U,W,ho,_,hu,hw,he⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  filter_upwards [hl.eventually (ho.mem_nhds (hu (Set.mem_singleton a)))] with S hs x hx
  change (l S,x) ∈ V
  exact interior_subset (he (show (l S,x) ∈ U ×ˢ W from ⟨hs,hw hx⟩))

omit [TopologicalSpace E] in
theorem UniformOn.point {G : Finset Site → E → F} {g : E → F}
    (h : UniformOn K G g) {x : E} (hx : x ∈ K) :
    Tendsto (fun S => G S x) atTop (𝓝 (g x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h ε he] with S hS using hS x hx

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

structure Jets (K : Set E) (L : Finset Site → E →L[ℝ] E) (f : E → ℝ) : Prop where
  analytic : ∀ x ∈ K, AnalyticAt ℝ f x
  value : UniformOn K (fun S => f ∘ L S) f
  first : UniformOn K (fun S => fderiv ℝ (f ∘ L S)) (fderiv ℝ f)
  every : ∀ n, UniformOn K (fun S => iteratedFDeriv ℝ n (f ∘ L S)) (iteratedFDeriv ℝ n f)

set_option maxHeartbeats 1600000 in
theorem pullback {f : E → ℝ} (hK : IsCompact K) (W : E →L[ℝ] E)
    (L : Finset Site → E →L[ℝ] E)
    (hl : Tendsto (fun S => W.comp (L S)) atTop (𝓝 W))
    (hf : ∀ x ∈ K, AnalyticAt ℝ f (W x)) :
    Jets K L (f ∘ W) where
  analytic := fun x hx => (hf x hx).comp (W.analyticAt x)
  value := uniform_on (a := W) (l := fun S => W.comp (L S)) (G := fun z : Space E => f (z.1 z.2)) hK
    (fun x hx => (apply_smooth (L:=W) (x:=x) (hf x hx)).continuousAt) hl
  first := uniform_on (a := W) (l := fun S => W.comp (L S)) (G := fun z : Space E => fderiv ℝ (f ∘ z.1) z.2) hK
    (fun x hx => (first_smooth (L:=W) (x:=x) (hf x hx)).continuousAt) hl
  every := fun n => uniform_on (a := W) (l := fun S => W.comp (L S)) (G := fun z : Space E => iteratedFDeriv ℝ n (f ∘ z.1) z.2) hK
    (fun x hx => (derivative_smooth (L:=W) (x:=x) (hf x hx) n).continuousAt) hl

#print axioms uniform_on
#print axioms pullback
end ADM.Quantum.TorusAtlas
