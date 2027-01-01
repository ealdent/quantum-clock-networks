import OscillatorApproxNet

/-! # Compact parameter patches of positive smooth clocks -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

open Set

private abbrev period := 2 * Real.pi
private def cell : Set Point := Icc 0 (fun _ => period)

/-- Reduce all labels at once, as in the torus variation argument. -/
private theorem representative (x : Point) : ∃ y ∈ cell, ∀ f : R, eval y f = eval x f := by
  obtain ⟨a,ha⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) 0).exists
  obtain ⟨b,hb⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 1) 0).exists
  obtain ⟨c,hc⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 2) 0).exists
  rw [zero_add] at ha hb hc
  let y := x - a • (period • axis 0) - b • (period • axis 1) - c • (period • axis 2)
  refine ⟨y,?_,fun f => ?_⟩
  · have bounds (i : Fin 3) : y i ∈ Icc (0 : ℝ) period := by
      fin_cases i
      · simpa [y,axis,period,mul_comm] using Ico_subset_Icc_self ha
      · simpa [y,axis,period,mul_comm] using Ico_subset_Icc_self hb
      · simpa [y,axis,period,mul_comm] using Ico_subset_Icc_self hc
    exact ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩
  · unfold y period
    exact ((periodic f 2).sub_zsmul_eq c).trans
      (((periodic f 1).sub_zsmul_eq b).trans ((periodic f 0).sub_zsmul_eq a))

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- Joint parameter and spatial continuity is the topology used here. -/
def JointOn (F : X → R) (S : Set X) : Prop :=
  ContinuousOn (fun y : X × Point => eval y.2 (F y.1)) (S ×ˢ univ)

theorem JointOn.bound {F : X → R} (h : JointOn F S) (hc : IsCompact S) :
    ∃ M : ℝ, ∀ x ∈ S, ∀ y, |eval y (F x)| ≤ M := by
  have q := hc.prod (show IsCompact cell from isCompact_Icc)
  obtain ⟨B,b⟩ := q.exists_bound_of_continuousOn
    (ContinuousOn.mono h (fun _ h => ⟨h.1,mem_univ _⟩))
  refine ⟨B,fun x hx y => ?_⟩
  obtain ⟨z,hz,e⟩ := representative y
  rw [←e (F x)]
  exact b (x,z) ⟨hx,hz⟩

theorem JointOn.band {F : X → R} (h : JointOn F S) (hc : IsCompact S)
    (hp : ∀ x ∈ S, Profile.Positive (F x)) :
    ∃ K : Band, ∀ x ∈ S, ∀ y, eval y (F x) ∈ K.interval := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨⟨1,1,one_pos,le_rfl⟩,fun _ hx => False.elim hx⟩
  obtain ⟨B,b⟩ := h.bound hc
  have q := hc.prod (show IsCompact cell from isCompact_Icc)
  have ne : cell.Nonempty := ⟨0,left_mem_Icc.mpr (fun _ => Real.two_pi_pos.le)⟩
  obtain ⟨w,hw,low⟩ := q.exists_isMinOn (hne.prod ne)
    (ContinuousOn.mono h (fun _ h => ⟨h.1,mem_univ _⟩))
  have up (x) (hx : x ∈ S) (y) := (le_abs_self _).trans (b x hx y)
  refine ⟨⟨eval w.2 (F w.1),B,hp _ hw.1 _,up _ hw.1 _⟩,fun x hx y => ⟨?_,up x hx y⟩⟩
  obtain ⟨z,hz,e⟩ := representative y
  rw [←e (F x)]
  exact low (show (x,z) ∈ S ×ˢ cell from ⟨hx,hz⟩)

variable (m : ℝ) {c : ℝ} (hc : c ≠ 0) (σ₀ : R) (p : P)

/-- A single net, uniform on any compact patch in a finite-dimensional
span, simultaneously over all bounded directions in that span. -/
theorem compact_patch (W : Submodule ℝ R) [FiniteDimensional ℝ W]
    {F : X → R} (h : JointOn F S) (hs : IsCompact S)
    (hp : ∀ x ∈ S, Profile.Positive (F x)) (hw : ∀ x ∈ S, F x ∈ W)
    (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in refinement, ∀ x ∈ S, ∀ r ∈ W, (∀ y, |eval y r| ≤ M) →
      Error m c σ₀ p (approximant m hc σ₀ p i) (F x) r ε := by
  obtain ⟨K,hK⟩ := h.band hs hp
  filter_upwards [graph m hc σ₀ p W K M ε he] with i hi x hx r hr hr'
  exact hi ⟨F x,r,hK x hx,hr'⟩ (hw _ hx) hr

/-- A fixed smooth lapse can point outside the patch. The net of
approximants is unchanged when the lapse is chosen. -/
theorem compact_direction (W : Submodule ℝ R) [FiniteDimensional ℝ W]
    {F : X → R} (h : JointOn F S) (hs : IsCompact S)
    (hp : ∀ x ∈ S, Profile.Positive (F x)) (hw : ∀ x ∈ S, F x ∈ W)
    (r : R) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in refinement, ∀ x ∈ S,
      Error m c σ₀ p (approximant m hc σ₀ p i) (F x) r ε := by
  let V := W ⊔ Submodule.span ℝ ({r} : Set R)
  have hW := (Submodule.fg_iff_finiteDimensional W).mpr inferInstance
  letI : FiniteDimensional ℝ V :=
    (Submodule.fg_iff_finiteDimensional V).mp (hW.sup (Submodule.fg_span_singleton _))
  obtain ⟨M,b⟩ := torus_bound r
  have hw' : ∀ x ∈ S, F x ∈ V := fun x hx => Submodule.mem_sup_left (hw x hx)
  have hr : r ∈ V := Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))
  filter_upwards [compact_patch m hc σ₀ p V h hs hp hw' M ε he] with i hi x hx
  exact hi x hx r hr b

#print axioms JointOn.band
#print axioms compact_patch
#print axioms compact_direction
end ADM.Quantum.HalfFock.Oscillator.Approx
