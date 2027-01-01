import TorusUnitaryStability

/-! # Uniform convergence of the propagator on compact time intervals -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Set Filter
open scoped Topology InnerProductSpace NNReal ComplexConjugate
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

namespace Path
attribute [local instance] realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Path E) (κ : ℝ) {α : Type} {l : Filter α} {a b : ℝ}

/-- Both time arguments can move in the closed interval. -/
theorem uniform (F : α → Path E)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ r ∈ Icc a b, ‖(F i).H r - A.H r‖ < ε) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖(F i).U κ s t - A.U κ s t‖ < ε := by
  intro ε he
  let L := |κ| * |b-a|
  have hL : 0 ≤ L := by unfold L; positivity
  let δ := ε / (L + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hlt : |κ| * δ * (b-a) < ε := by
    calc
      _ ≤ |κ| * δ * |b-a| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = δ * L := by unfold L; ring
      _ < δ * (L+1) := mul_lt_mul_of_pos_left (lt_add_one L) hd
      _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h δ hd] with i hi
  exact fun s hs t ht => ((F i).interval_comparison A κ s t hs ht
    (fun r hr => (hi r hr).le)).trans_lt hlt

theorem tendstoUniformlyOn (F : α → Path E)
    (h : TendstoUniformlyOn (fun i => (F i).H) A.H l (Icc a b)) :
    TendstoUniformlyOn (fun i (p : ℝ × ℝ) => (F i).U κ p.1 p.2)
      (fun p => A.U κ p.1 p.2) l (Icc a b ×ˢ Icc a b) := by
  have he (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ t ∈ Icc a b, ‖(F i).H t - A.H t‖ < ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with i hi
    intro t ht
    exact (dist_comm ((F i).H t) (A.H t) ▸ hi t ht : dist ((F i).H t) (A.H t) < ε)
  refine (Metric.tendstoUniformlyOn_iff (α:=E →L[ℂ] E)).mpr fun ε hε => ?_
  filter_upwards [A.uniform κ F he ε hε] with i hi
  intro p hp
  rw [dist_comm]
  exact hi p.1 hp.1 p.2 hp.2

theorem U_tendsto (F : α → Path E)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ r ∈ Icc a b, ‖(F i).H r - A.H r‖ < ε)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Tendsto (fun i => (F i).U κ s t) l (𝓝 (A.U κ s t)) := by
  refine (Metric.tendsto_nhds (α:=E →L[ℂ] E)).mpr fun ε hε => ?_
  filter_upwards [A.uniform κ F h ε hε] with i hi
  exact hi s hs t ht

theorem evolve_tendsto (F : α → Path E)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ r ∈ Icc a b, ‖(F i).H r - A.H r‖ < ε)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x : α → E} {y : E}
    (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => (F i).evolve κ s t (x i)) l (𝓝 (A.evolve κ s t y)) :=
  by
    have hc : Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hc.tendsto (A.U κ s t,y)).comp ((A.U_tendsto κ F h hs ht).prodMk_nhds hx)

#print axioms uniform
#print axioms tendstoUniformlyOn
#print axioms evolve_tendsto

end Path
end ADM.Quantum.TorusUnitary
