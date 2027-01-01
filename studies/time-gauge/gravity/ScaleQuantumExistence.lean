import ScaleQuantumEquation
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Existence on the entire prescribed time interval

The Picard radius in time can be chosen independently of the state and
the initial time in a small interval. Uniqueness patches the local
solutions on intersecting intervals, including on unbounded windows.
-/
noncomputable section

namespace ADM.Quantum.ScaleQuantum
open Set Filter ComplexConjugate
open scoped Topology ContDiff InnerProductSpace

open scoped NNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : ℝ → ι → ι → ℂ} {J K : Set ℝ} {κ s t : ℝ}
variable {ψ φ : ℝ → State ι}

/-- The closed-interval Picard estimate scales with the initial norm.
In particular the time condition does not deteriorate for large inputs. -/
private theorem picard {a b : ℝ} {B : ℝ≥0} (κ : ℝ)
    (hC : ContinuousOn (fun t => generator κ (H t)) (Icc a b))
    (hB : ∀ t ∈ Icc a b, ‖generator κ (H t)‖ ≤ (B : ℝ))
    (hd : (b - a) * (2 * (B : ℝ)) ≤ 1)
    (hs : s ∈ Ioo a b) (x : State ι) :
    ∃ ψ, ψ s = x ∧ Solves κ H (Ioo a b) ψ := by
  let r := ‖x‖₊
  let s' : Icc a b := ⟨s, Ioo_subset_Icc_self hs⟩
  have hp : IsPicardLindelof (fun t => ⇑(generator κ (H t))) s' 0 (2 * r) r (B * (2 * r)) B := by
    constructor
    · intro t ht
      exact ((generator κ (H t)).lipschitz.weaken
        (NNReal.coe_le_coe.mp (hB t ht))).lipschitzOnWith
    · exact fun _ _ => hC.clm_apply continuousOn_const
    · intro t ht y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [NNReal.coe_mul]
      exact ((generator κ (H t)).le_opNorm y).trans
        (mul_le_mul (hB t ht) hy (norm_nonneg _) B.coe_nonneg)
    · simp only [s', NNReal.coe_mul, NNReal.coe_two]
      calc
        _ ≤ ((B : ℝ) * (2 * (r : ℝ))) * (b - a) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact max_le (sub_le_sub_left hs.1.le b) (sub_le_sub_right hs.2.le a)
        _ = ((b - a) * (2 * (B : ℝ))) * (r : ℝ) := by ring
        _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right hd r.coe_nonneg
        _ = 2 * (r : ℝ) - (r : ℝ) := by ring
  have hx : x ∈ Metric.closedBall 0 (r : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_rfl
  obtain ⟨ψ, he, hψ⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt hx
  exact ⟨ψ, he, fun t ht =>
    (hψ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- Around every time there is one interval for all starting times and vectors. -/
theorem Window.local_solutions (W : Window H J) (κ : ℝ) (ht : t ∈ J) :
    ∃ V : Set ℝ, IsOpen V ∧ Convex ℝ V ∧ V ⊆ J ∧ t ∈ V ∧
      ∀ s ∈ V, ∀ x : State ι, ∃ ψ, ψ s = x ∧ Solves κ H V ψ := by
  let B : ℝ≥0 := ‖generator κ (H t)‖₊ + 1
  have hB : ‖generator κ (H t)‖ < (B : ℝ) := by simp [B]
  have hpos : 0 < (B : ℝ) := (norm_nonneg _).trans_lt hB
  have hc := (W.continuous_generator κ).continuousAt (W.isOpen.mem_nhds ht)
  have hb : ∀ᶠ u in 𝓝 t, u ∈ J ∧ ‖generator κ (H u)‖ < (B : ℝ) :=
    (W.isOpen.eventually_mem ht).and (hc.norm.tendsto.eventually (gt_mem_nhds hB))
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hb
  let d := min r (1 / (4 * (B : ℝ)))
  have hd : 0 < d := lt_min hr (by positivity)
  have hd' : d * (4 * (B : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hall := (Metric.closedBall_subset_closedBall (show d ≤ r from min_le_left _ _)).trans hsub
  rw [Real.closedBall_eq_Icc] at hall
  have hin : Icc (t - d) (t + d) ⊆ J := fun _ hu => (hall hu).1
  refine ⟨Ioo (t - d) (t + d), isOpen_Ioo, convex_Ioo _ _, Ioo_subset_Icc_self.trans hin,
    ⟨sub_lt_self t hd, lt_add_of_pos_right t hd⟩, fun _ hs x => ?_⟩
  refine picard κ ((W.continuous_generator κ).mono hin)
    (B := B) (fun _ hu => (hall hu).2.le) ?_ hs x
  linarith

theorem Solves.congr (h : Solves κ H J ψ) (ho : IsOpen J) (he : EqOn φ ψ J) :
    Solves κ H J φ := by
  intro t ht
  rw [he ht]
  exact (h t ht).congr_of_eventuallyEq ((ho.eventually_mem ht).mono fun _ hu => he hu)

/-- A datum can be continued from s past t on a single open subinterval. -/
private def Reaches (κ : ℝ) (H : ℝ → ι → ι → ℂ) (J : Set ℝ) (s t : ℝ) : Prop :=
  ∀ x : State ι, ∃ (V : Set ℝ) (ψ : ℝ → State ι), IsOpen V ∧ Convex ℝ V ∧
    V ⊆ J ∧ s ∈ V ∧ t ∈ V ∧ ψ s = x ∧ Solves κ H V ψ

private theorem Reaches.trans {u : ℝ} (W : Window H J)
    (h : Reaches κ H J s t) (g : Reaches κ H J t u) : Reaches κ H J s u := by
  classical
  intro x
  obtain ⟨V, f, hV, cV, v, hs, ht, hx, hf⟩ := h x
  obtain ⟨D, g, hD, cD, d, ht', hu, he, hg⟩ := g (f t)
  have overlap := W.restrict (hV.inter hD) (cV.inter cD) (inter_subset_left.trans v)
  have eq : EqOn f g (V ∩ D) := overlap.unique (hf.mono inter_subset_left)
    (hg.mono inter_subset_right) (show t ∈ V ∩ D from ⟨ht, ht'⟩) he.symm
  have hfg : EqOn (V.piecewise f g) g D := by
    intro r hr
    by_cases hv : r ∈ V
    · exact (V.piecewise_eqOn f g hv).trans (eq ⟨hv, hr⟩)
    · exact V.piecewise_eq_of_notMem f g hv
  refine ⟨V ∪ D, V.piecewise f g, hV.union hD,
    (cV.isPreconnected.union' ⟨t, ht, ht'⟩ cD.isPreconnected).convex, union_subset v d,
    Or.inl hs, Or.inr hu, (V.piecewise_eqOn f g hs).trans hx, ?_⟩
  intro r hr
  exact hr.elim (hf.congr hV (V.piecewise_eqOn f g) r) (hg.congr hD hfg r)

private theorem Window.reaches (W : Window H J) (κ : ℝ) (hs : s ∈ J) (ht : t ∈ J) :
    Reaches κ H J s t := by
  have hloc (r : ℝ) (hr : r ∈ J) :
      ∀ᶠ u in 𝓝[J] r, Reaches κ H J r u ∧ Reaches κ H J u r := by
    obtain ⟨V, ho, hc, v, hvr, h⟩ := W.local_solutions κ hr
    refine ((ho.eventually_mem hvr).filter_mono nhdsWithin_le_nhds).mono fun u hu => ⟨?_, ?_⟩
    · intro x
      obtain ⟨ψ, e, hψ⟩ := h r hvr x
      exact ⟨V, ψ, ho, hc, v, hvr, hu, e, hψ⟩
    · intro x
      obtain ⟨ψ, e, hψ⟩ := h u hu x
      exact ⟨V, ψ, ho, hc, v, hu, hvr, e, hψ⟩
  exact (W.convex.isPreconnected.induction₂
    (fun r u => Reaches κ H J r u ∧ Reaches κ H J u r) hloc
    (fun _ _ _ _ _ _ a b => ⟨a.1.trans W b.1, b.2.trans W a.2⟩)
    (fun _ _ _ _ a => a.symm) hs ht).1

/-- Solve on the *whole* interval for any initial time and vector, using
the zero representative outside the interval. No bound on H over J is assumed. -/
theorem Window.exists_solution (W : Window H J) (κ : ℝ) (hs : s ∈ J) (x : State ι) :
    ∃ ψ, ψ s = x ∧ Solves κ H J ψ ∧ ∀ u ∉ J, ψ u = 0 := by
  classical
  choose V f hV using fun t (ht : t ∈ J) => W.reaches κ hs ht x
  let ψ := fun t => if ht : t ∈ J then f t ht t else 0
  have heq (t : ℝ) (ht : t ∈ J) : EqOn ψ (f t ht) (V t ht) := by
    obtain ⟨ho, hc, v, hvs, _, hx, hf⟩ := hV t ht
    intro u hu
    have h := v hu
    obtain ⟨ho', hc', _, hvs', hvu, hx', hf'⟩ := hV u h
    have overlap := W.restrict (ho'.inter ho) (hc'.inter hc) (inter_subset_right.trans v)
    dsimp only [ψ]
    rw [dif_pos h]
    exact overlap.unique (hf'.mono inter_subset_left) (hf.mono inter_subset_right)
      (show s ∈ V u h ∩ V t ht from ⟨hvs', hvs⟩) (hx'.trans hx.symm) ⟨hvu, hu⟩
  refine ⟨ψ, ?_, ?_, fun t ht => dif_neg ht⟩
  · obtain ⟨_, _, _, hvs, _, hx, _⟩ := hV s hs
    exact (heq s hs hvs).trans hx
  · intro t ht
    obtain ⟨ho, _, _, _, hvt, _, hf⟩ := hV t ht
    exact hf.congr ho (heq t ht) t hvt

#print axioms Window.local_solutions
#print axioms Window.exists_solution
end ADM.Quantum.ScaleQuantum
