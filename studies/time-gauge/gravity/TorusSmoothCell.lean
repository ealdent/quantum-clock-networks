import TorusSmoothJets

/-! # Compact-uniform spatial jet bounds at every sufficiently large cutoff -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Smooth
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
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout projection sectionTT piece)
open TensorForm (K K_ge_one K_pos)
open LatticeAtlas (site)
open TorusMetric
variable {s c t : ℝ} {d : State} {u : Atlas s c} {S : Finset Site}

open Set
private abbrev period := 2 * Real.pi
private def cellBox : Set Point := Icc 0 (fun _ => period)

/-- Every point has a single representative valid for all periodic fields. -/
private theorem representative (x : Point) : ∃ y ∈ cellBox, ∀ f : R, eval y f = eval x f := by
  obtain ⟨a, ha⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) 0).exists
  obtain ⟨b, hb⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 1) 0).exists
  obtain ⟨c, hc⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 2) 0).exists
  rw [zero_add] at ha hb hc
  let y := x - a • (period • axis 0) - b • (period • axis 1) - c • (period • axis 2)
  refine ⟨y, ?_, fun f => ?_⟩
  · have bounds (i : Fin 3) : y i ∈ Icc (0 : ℝ) period := by
      fin_cases i
      · simpa [y, axis, period, mul_comm] using Ico_subset_Icc_self ha
      · simpa [y, axis, period, mul_comm] using Ico_subset_Icc_self hb
      · simpa [y, axis, period, mul_comm] using Ico_subset_Icc_self hc
    exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩
  · unfold y period
    exact ((periodic f 2).sub_zsmul_eq c).trans
      (((periodic f 1).sub_zsmul_eq b).trans ((periodic f 0).sub_zsmul_eq a))




/-- Joint state and spatial regularity supplied by the analytic gauge construction. -/
def HasJets (s t : ℝ) (F : Mat State) : Prop :=
  ∀ {C : Set (State × Point)}, IsCompact C → (∀ y ∈ C, Ball s t y.1) → ∀ i j,
    Jets C spatialCut (read F i j)

variable {C : Set State} {F : Mat State}

theorem HasJets.analytic (hf : HasJets s t F) (hd : Ball s t d) (a b : I) (y : Point) :
    AnalyticAt ℝ (sample (fun e => F e a b)) (d,y) :=
  (hf (C:={(d,y)}) isCompact_singleton (by simpa) a b).analytic (d,y) (mem_singleton _)

def LocalBound (C : Set State) (F : Mat State) : Prop :=
  ∀ (a b : I) (js : List I), ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S in atTop, ∀ d ∈ C, ∀ y,
    |eval y (partials js (F (cutoff S d) a b))| ≤ B ∧
    |eval y (partials js (F d a b))| ≤ B

private theorem compact_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K : Set E} {L : Finset Site → E →L[ℝ] E}
    (hk : IsCompact K) (h : Jets K L f) (n : ℕ)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ →L[ℝ] ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S in atTop, ∀ y ∈ K,
      |D (iteratedFDeriv ℝ n (f ∘ L S) y)| ≤ B ∧ |D (iteratedFDeriv ℝ n f y)| ≤ B := by
  let G := iteratedFDeriv ℝ n f
  have ct : ContinuousOn G K := by
    intro y hy
    have m : DifferentiableAt ℝ G y :=
      ((h.analytic y hy).contDiffAt (n:=ω)).differentiableAt_iteratedFDeriv (by simp)
    exact m.continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (f:=G) ct
  refine ⟨‖D‖ * (1+|M|),by positivity,?_⟩
  filter_upwards [h.every n 1 zero_lt_one] with S hS y hy
  have t0 := (hM _ hy).trans (le_abs_self _)
  have t1 : ‖iteratedFDeriv ℝ n (f ∘ L S) y‖ ≤ 1 + |M| := by
    simpa only [dist_zero_right] using
      (dist_triangle _ (G y) 0).trans (add_le_add (hS _ hy).le
        (show dist (G y) 0 ≤ |M| by rw [dist_zero_right]; exact t0))
  exact ⟨(D.le_opNorm _).trans (mul_le_mul_of_nonneg_left t1 (norm_nonneg _)),
    (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (t0.trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _))⟩

theorem HasJets.local_bound (hf : HasJets s t F)
    (hk : IsCompact C) (hd : ∀ y ∈ C, Ball s t y) : LocalBound C F := by
  intro a b js
  let f := fun e => F e a b
  have h := hk.prod (isCompact_Icc (a := (0:Point)) (b := fun _ => period))
  have r : Jets (C ×ˢ cellBox) spatialCut (sample f) := hf h (fun y hy => hd _ hy.1) a b
  obtain ⟨M,hM,hh⟩ := compact_bound h r js.length (probeJet js)
  refine ⟨M,hM,?_⟩
  filter_upwards [hh] with S hS d hdc x
  obtain ⟨y,hy,ey⟩ := representative x
  rw [← ey,← ey]
  have eh : (d,y) ∈ C ×ˢ cellBox := ⟨hdc,hy⟩
  have hfS : AnalyticAt ℝ (sample (fun z => f (cutoff S z))) (d,y) :=
    AnalyticAt.comp (f:=spatialCut S) (g:=sample f)
      (hf.analytic ((hd d hdc).truncate S) a b y) ((spatialCut S).analyticAt _)
  rw [jet_identity (f:=fun z => f (cutoff S z)) js hfS,
    jet_identity (f:=f) js (r.analytic _ eh)]
  exact hS _ eh

theorem HasJets.spatial (hf : HasJets s t F) (hk : IsCompact C)
    (hd : ∀ y ∈ C, Ball s t y) (a b : I) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S in atTop, ∀ d ∈ C, ∀ x, |eval x (F (cutoff S d) a b - F d a b)| ≤ ε := by
  have h : IsCompact (C ×ˢ cellBox) := hk.prod isCompact_Icc
  have r := hf h (fun y hy => hd _ hy.1) a b
  filter_upwards [r.value ε he] with S hS d hdc x
  obtain ⟨y,hy,ey⟩ := representative x
  rw [← ey,map_sub,← Real.dist_eq]
  exact (hS (d,y) ⟨hdc,hy⟩).le

#print axioms HasJets.spatial
#print axioms HasJets.local_bound
end ADM.Quantum.TorusAtlas.Smooth
