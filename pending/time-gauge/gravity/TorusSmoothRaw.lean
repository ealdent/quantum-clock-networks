import TorusSmoothStrong

/-! # Spatial jets before projection, for the complete metric including scale -/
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
variable {C : Set State} {F : Mat State}

def fundamental : Set Point := Icc 0 (fun _ => 2*Real.pi)

theorem fold_cell (x : Point) : ∃ y ∈ fundamental, ∀ a : R, eval y a = eval x a := by
  choose n hn using fun i => (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x i) 0).exists
  let T := 2*Real.pi
  have h (i : I) : x i - n i • T ∈ Icc (0:ℝ) T := by
    simpa only [zero_add] using Ico_subset_Icc_self (hn i)
  let y := x - n 0 • (T • axis 0) - n 1 • (T • axis 1) - n 2 • (T • axis 2)
  have ey (i : I) : y i = x i - n i • T := by fin_cases i <;> simp [y,axis,mul_comm]
  refine ⟨y,⟨fun i => by rw [ey]; exact (h i).1,fun i => by rw [ey]; exact (h i).2⟩,?_⟩
  intro a
  exact ((periodic a 2).sub_zsmul_eq (n 2)).trans
    (((periodic a 1).sub_zsmul_eq (n 1)).trans ((periodic a 0).sub_zsmul_eq (n 0)))

private theorem apply_uniform {A E : Type} [TopologicalSpace A] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Z : Set A} {G : Finset Site → A → E} {g : A → E}
    (h : UniformOn Z G g) (p : E →L[ℝ] ℝ) :
    UniformOn Z (fun S x => p (G S x)) (fun x => p (g x)) := by
  intro ε he
  have hn : 0 < ‖p‖ + 1 := by positivity
  filter_upwards [h _ (div_pos he hn)] with S hs x hx
  rw [dist_eq_norm,← map_sub]
  have b := (lt_div_iff₀ hn).mp (hs x hx)
  rw [dist_eq_norm] at b
  exact (p.le_opNorm _).trans_lt (by nlinarith only [b,norm_nonneg (G S x - g x)])

theorem HasJets.raw_limit (hf : HasJets s t F) (hk : IsCompact C)
    (hd : ∀ d ∈ C, Ball s t d) :
    SpatialLimit C (fun S d => F (cutoff S d)) F := by
  intro a b js ε he
  let f := fun e => F e a b
  have h : IsCompact (C ×ˢ fundamental) := hk.prod isCompact_Icc
  have r : Jets (C ×ˢ fundamental) spatialCut (sample f) := hf h (fun y hy => hd _ hy.1) a b
  have e := apply_uniform (E:=ContinuousMultilinearMap ℝ (fun _ : Fin js.length => JointSpace) ℝ) (r.every js.length) (probeJet js)
  filter_upwards [e ε he] with S hs d hdc x
  obtain ⟨y,hy,ey⟩ := fold_cell x
  have hfS : AnalyticAt ℝ (sample (fun z => f (cutoff S z))) (d,y) :=
    AnalyticAt.comp (f:=spatialCut S) (g:=sample f)
      (hf.analytic ((hd d hdc).truncate S) a b y) ((spatialCut S).analyticAt _)
  rw [← ey,← ey,jet_identity (f:=fun z => f (cutoff S z)) js hfS,
    jet_identity (f:=f) js (r.analytic (d,y) ⟨hdc,hy⟩),← Real.dist_eq]
  exact hs (d,y) ⟨hdc,hy⟩

#print axioms HasJets.raw_limit
end ADM.Quantum.TorusAtlas.Smooth
