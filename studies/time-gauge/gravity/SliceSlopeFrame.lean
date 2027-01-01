import SliceSlope

/-! # Admissible periodic graphs through two events

Openness is tested on the finite-dimensional family, without putting a topology
on the graph space. Joint smoothness of the immersion jets gives a single
parameter neighborhood over each compact set of spatial labels.
-/

noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- A graph on the cover. Only its time component is periodic. -/
def slopeGraph (F : X → ℝ) : Surface := fun z => (F z, z)

/-- Both prescribed first jets on the same smooth periodic graph. -/
structure SlopeRealizes (F : X → ℝ) (x y : X) (t s : ℝ) (p q : X) : Prop where
  smooth : ContDiff ℝ ∞ F
  periodic : ∀ i : Fin 3, Function.Periodic F ((2 * Real.pi) • TorusSpace.axis i)
  left : F x = t
  right : F y = s
  slope_left : ∀ v, fderiv ℝ F x v = dotProduct p v
  slope_right : ∀ v, fderiv ℝ F y v = dotProduct q v

variable {x y : X} {k : Fin 3} {t s : ℝ} {p q : X} {F : X → ℝ}

theorem slopeTime_realizes (h : Real.cos (x k - y k) ≠ 1) (t : ℝ) (a : ℝ × X × X) :
    SlopeRealizes (slopeTime x y k t a) x y t a.1 a.2.1 a.2.2 :=
  ⟨slopeTime_smooth x y k t a, slopeTime_periodic x y k t a,
   slopeTime_left h t a, slopeTime_right x y k t a,
   slopeTime_fderiv_left h t a, slopeTime_fderiv_right x y k t a⟩

theorem SlopeRealizes.graph_smooth (h : SlopeRealizes F x y t s p q) :
    ContDiff ℝ ∞ (slopeGraph F) := h.smooth.prodMk contDiff_id

private theorem slopeGraph_jet {z r : X} {u : ℝ} (hd : DifferentiableAt ℝ F z)
    (hu : F z = u) (hr : ∀ v, fderiv ℝ F z v = dotProduct r v) :
    jet (slopeGraph F) z = ((u, z), (slopeCov r).prod (ContinuousLinearMap.id ℝ X)) := by
  have he : fderiv ℝ F z = slopeCov r :=
    ContinuousLinearMap.ext fun v => (hr v).trans (slopeCov_apply r v).symm
  apply Prod.ext
  · exact Prod.ext hu rfl
  · change fderiv ℝ (fun w => (F w, id w)) z = _
    rw [(hd.hasFDerivAt.prodMk (hasFDerivAt_id z)).fderiv, he]

theorem SlopeRealizes.jet_left (h : SlopeRealizes F x y t s p q) :
    jet (slopeGraph F) x = ((t, x), (slopeCov p).prod (ContinuousLinearMap.id ℝ X)) :=
  slopeGraph_jet (h.smooth.differentiable (by simp) x) h.left h.slope_left

theorem SlopeRealizes.jet_right (h : SlopeRealizes F x y t s p q) :
    jet (slopeGraph F) y = ((s, y), (slopeCov q).prod (ContinuousLinearMap.id ℝ X)) :=
  slopeGraph_jet (h.smooth.differentiable (by simp) y) h.right h.slope_right

/-- An arbitrary test on the graph can be retained when varying the second
time, then both slopes independently in a joint neighborhood. -/
theorem slopeTime_test (h : Real.cos (x k - y k) ≠ 1) {P : (X → ℝ) → Prop}
    (ht : ∀ᶠ a in 𝓝 ((t, 0, 0) : ℝ × X × X), P (slopeTime x y k t a)) :
    ∀ᶠ s in 𝓝 t, ∀ᶠ pq in 𝓝 ((0, 0) : X × X),
      ∃ F, SlopeRealizes F x y t s pq.1 pq.2 ∧ P F := by
  rw [nhds_prod_eq] at ht
  exact ht.curry.mono fun s hs => hs.mono fun pq hp =>
    ⟨slopeTime x y k t (s, pq), slopeTime_realizes h t (s, pq), hp⟩

theorem slopeTime_open_test (h : Real.cos (x k - y k) ≠ 1) {P : (X → ℝ) → Prop}
    (ho : IsOpen {a | P (slopeTime x y k t a)}) (ht : P (fun _ => t)) :
    ∀ᶠ s in 𝓝 t, ∀ᶠ pq in 𝓝 ((0, 0) : X × X),
      ∃ F, SlopeRealizes F x y t s pq.1 pq.2 ∧ P F := by
  apply slopeTime_test h
  apply ho.mem_nhds
  change P (slopeTime x y k t (t, 0, 0))
  rwa [slopeTime_zero]

private theorem family_jet_smooth {E : (ℝ × X × X) → Surface}
    (h : ContDiff ℝ ∞ (Function.uncurry E)) :
    ContDiff ℝ ∞ (fun w : (ℝ × X × X) × X => jet (E w.1) w.2) := by
  have hd : ContDiff ℝ ∞ (fun w : (ℝ × X × X) × X => fderiv ℝ (E w.1) w.2) := by
    apply ContDiff.fderiv (m := ∞) (f := fun w : (ℝ × X × X) × X => E w.1)
      (g := Prod.snd) _ contDiff_snd (by simp)
    exact h.comp₂ contDiff_fst.fst contDiff_snd
  exact h.prodMk hd

/-- The derivative in an immersion jet is taken in space, with the parameters fixed. -/
theorem slopeTime_jet_joint (x y : X) (k : Fin 3) (t : ℝ) :
    ContDiff ℝ ∞ (fun w : (ℝ × X × X) × X => jet (slopeGraph (slopeTime x y k t w.1)) w.2) :=
  family_jet_smooth (E := fun a => slopeGraph (slopeTime x y k t a))
    ((slopeTime_joint x y k t).prodMk contDiff_snd)

/-- The compact tube argument works for any open condition on immersion jets. -/
theorem slopeTime_mem_compact (x y : X) (k : Fin 3) {K : Set X} (hK : IsCompact K)
    {U : Set Jet} (ho : IsOpen U) (ht : ∀ z ∈ K, jet (fun w : X => (t, w)) z ∈ U) :
    ∀ᶠ a in 𝓝 ((t, 0, 0) : ℝ × X × X),
      ∀ z ∈ K, jet (slopeGraph (slopeTime x y k t a)) z ∈ U := by
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  apply (slopeTime_jet_joint x y k t).continuous.continuousAt.eventually
  apply ho.mem_nhds
  change jet (slopeGraph (slopeTime x y k t (t, 0, 0))) z ∈ U
  rw [slopeTime_zero]
  exact ht z hz

/-- A closed fundamental box in covering coordinates, including its boundary. -/
def slopeBox : Set X := Icc 0 (fun _ => 2 * Real.pi)

theorem slopeTime_frame (x y : X) (k : Fin 3) {f : Frame}
    (ht : ∀ z : X, jet (fun w : X => (t, w)) z ∈ f.dom) :
    ∀ᶠ a in 𝓝 ((t, 0, 0) : ℝ × X × X),
      ∀ z ∈ slopeBox, jet (slopeGraph (slopeTime x y k t a)) z ∈ f.dom :=
  slopeTime_mem_compact x y k (K := slopeBox) isCompact_Icc f.isOpen (fun z _ => ht z)

/-- Both chosen lifts are covered even when outside the fundamental box.
No periodicity of the abstract frame domain is needed. -/
theorem slopeTime_frame_realizes (h : SlopeSeparated x y) {f : Frame}
    (ht : ∀ z : X, jet (fun w : X => (t, w)) z ∈ f.dom) :
    ∀ᶠ s in 𝓝 t, ∀ᶠ pq in 𝓝 ((0, 0) : X × X),
      ∃ F, SlopeRealizes F x y t s pq.1 pq.2 ∧
        ∀ z ∈ insert x (insert y slopeBox), jet (slopeGraph F) z ∈ f.dom := by
  obtain ⟨k, hk⟩ := h
  exact slopeTime_test hk (P := fun F => ∀ z ∈ insert x (insert y slopeBox),
    jet (slopeGraph F) z ∈ f.dom) (slopeTime_mem_compact x y k
      ((show IsCompact slopeBox from isCompact_Icc).insert y |>.insert x)
      f.isOpen (fun z _ => ht z))

#print axioms slopeTime_realizes
#print axioms SlopeRealizes.jet_left
#print axioms SlopeRealizes.jet_right
#print axioms slopeTime_test
#print axioms slopeTime_open_test
#print axioms slopeTime_jet_joint
#print axioms slopeTime_mem_compact
#print axioms slopeTime_frame
#print axioms slopeTime_frame_realizes

end ADM.Slice
