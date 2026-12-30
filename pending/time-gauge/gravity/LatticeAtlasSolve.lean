import LatticeAtlasWindow

/-! # One positive radius works uniformly over the full input space -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {h k : Mat E} {M D : ℝ}

theorem input_control (hh : Profile h) (hm : 0 < M) :
    ∀ᶠ t in 𝓝 (0:ℝ), Control (t • h) M := by
  have e (i j : I) : ∀ᶠ t in 𝓝 (0:ℝ), Cost (fun s => (t • h) s i j) M :=
    ((hh.scaled i j).small (by simp)) M hm
  have p (k i j : I) :
      ∀ᶠ t in 𝓝 (0:ℝ), Cost (fun s => dT chart k ((t • h) s) i j) M := by
    simp only [dT,Pi.smul_apply,Derivation.map_smul]
    exact ((hh.d k i j).small (by simp)) M hm
  have h₁ := eventually_all.mpr fun i => eventually_all.mpr (e i)
  have h₂ := eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr (p k i)
  filter_upwards [h₁,h₂] with t ht hv
  exact ⟨ht,hv⟩

theorem prepared (hk : Profile k) (a : ℝ) (l : E →L[ℝ] ℝ) (hm : 0 < M) :
    ∀ᶠ t in 𝓝 (0:ℝ), Mcost (prepare a l k t) M := by
  have h := (redshift_bound a l).mul (redshift_bound a l)
  have e (i j : I) : Small (fun t s => prepare a l k t s i j) := by
    have b := h.times ((hk.scaled i j).small (by simp))
    simpa only [prepare,Pi.mul_def,Pi.smul_apply,sq,mul_smul,smul_mul_assoc,one_mul] using b
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => e i j M hm

theorem patch (hh : Profile h) (hk : Profile k) (a c : ℝ) (l : E →L[ℝ] ℝ) :
    ∃ M D : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
      Patch (base h t) (amount a c l t) (prepare a l k t) (t • h) M D := by
  obtain ⟨D,_,hd⟩ := amount_bound a c l
  obtain ⟨M,hr⟩ := radius_exists D
  have hm := pow_pos hr.pos 2
  refine ⟨M,D,?_⟩
  filter_upwards [hh.metric,input_control hh hr.pos,prepared hk a l hm,hd,
    hh.inverse_bound,hh.curvature _ hm] with t hq hA hB hd hw hv
  exact ⟨hr,hq,hA,fun s => ((hk.tt s).scale t).scale _,hB,hd,hw,hv⟩

theorem solve_profile (hh : Profile h) (hk : Profile k) (a c : ℝ) (l : E →L[ℝ] ℝ) :
    ∃ (t M D : ℝ) (Z : Mat E), 0 < t ∧
      Patch (base h t) (amount a c l t) (prepare a l k t) (t • h) M D ∧
      Regular (linked (base h t) (amount a c l t) (prepare a l k t)) Z (2*M) ∧
      system (base h t) (amount a c l t) (prepare a l k t) Z = 0 := by
  obtain ⟨M,D,hv⟩ := patch hh hk a c l
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hw⟩ := (ht.and (hv.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨Z,hz,he⟩ := hw.solve
  exact ⟨t,M,D,Z,ht,hw,hz,he⟩

#print axioms solve_profile
end ADM.Quantum.LatticeAtlas
