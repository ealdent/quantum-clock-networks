import LatticeChartSolve

/-! # A common window for metric, momentum and scale -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)

def redshift (a : ℝ) (l : E →L[ℝ] ℝ) (t : ℝ) (s : E) := a + t * Real.sin (l s)

def amount (a c : ℝ) (l : E →L[ℝ] ℝ) (t : ℝ) (s : E) := (2/c)*redshift a l t s

def prepare (a : ℝ) (l : E →L[ℝ] ℝ) (k : Mat E) (t : ℝ) (s : E) :=
  (redshift a l t s)^2 • t • k s

theorem redshift_bound (a : ℝ) (l : E →L[ℝ] ℝ) :
    Bounded (fun t s => redshift a l t s • (1:R)) := by
  have b := (Tame.param (Tame.const (Cost.sine l)).bound).bound
  have e : Tame (fun (_ : ℝ) (_ : E) => a • (1:R)) :=
    Tame.fixed (.scale _ .one)
  simpa only [redshift,add_smul,mul_smul,Pi.add_def,Pi.smul_def] using e.bound.add b

theorem amount_bound (a c : ℝ) (l : E →L[ℝ] ℝ) :
    Bounded (fun t s => amount a c l t s • (1:R)) := by
  have h := (Tame.fixed (E:=E) (.scale (2/c) .one)).bound.mul (redshift_bound a l)
  simpa only [amount,mul_smul,Pi.mul_def,smul_mul_assoc,one_mul] using h

variable {h k : Mat E} {M D : ℝ}

theorem shape_control (hh : Shape h) (hm : 0 < M) :
    ∀ᶠ t in 𝓝 (0:ℝ), Control (t • h) M := by
  have e (i j : I) : ∀ᶠ t in 𝓝 (0:ℝ), Cost (fun s => (t • h) s i j) M :=
    ((hh.modes i j).param.small (by simp)) M hm
  have p (k i j : I) :
      ∀ᶠ t in 𝓝 (0:ℝ), Cost (fun s => dT chart k ((t • h) s) i j) M := by
    simp only [dT,Pi.smul_apply,Derivation.map_smul]
    exact (((hh.modes i j).d k).param.small (by simp)) M hm
  have h₁ := eventually_all.mpr fun i => eventually_all.mpr (e i)
  have h₂ := eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr (p k i)
  filter_upwards [h₁,h₂] with t ht hv
  exact ⟨ht,hv⟩

theorem prepare_small (hk : Shape k) (a : ℝ) (l : E →L[ℝ] ℝ) (hm : 0 < M) :
    ∀ᶠ t in 𝓝 (0:ℝ), Mcost (prepare a l k t) M := by
  have h := (redshift_bound a l).mul (redshift_bound a l)
  have e (i j : I) : Small (fun t s => prepare a l k t s i j) := by
    have b := h.times ((hk.modes i j).param.small (by simp))
    simpa only [prepare,Pi.mul_def,Pi.smul_apply,sq,mul_smul,smul_mul_assoc,one_mul] using b
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => e i j M hm

theorem window (hh : Shape h) (hk : Shape k) (a c : ℝ) (l : E →L[ℝ] ℝ) :
    ∃ M D : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
      Window (base h t) (amount a c l t) (prepare a l k t) (t • h) M D := by
  obtain ⟨D,_,hd⟩ := amount_bound a c l
  obtain ⟨M,hr⟩ := radius_exists D
  have hm := pow_pos hr.pos 2
  refine ⟨M,D,?_⟩
  filter_upwards [hh.metric,shape_control hh hr.pos,prepare_small hk a l hm,hd,
    hh.inverse_bound,hh.curvature _ hm] with t hq hA hB hd hw hv
  exact ⟨hr,hq,hA,fun s => ((hk.tt s).scale t).scale _,hB,hd,hw,hv⟩

theorem joint_box (hh : Shape h) (hk : Shape k) (a c : ℝ) (l : E →L[ℝ] ℝ) :
    ∃ (t M D : ℝ) (Z : Mat E), 0 < t ∧
      Window (base h t) (amount a c l t) (prepare a l k t) (t • h) M D ∧
      Regular (linked (base h t) (amount a c l t) (prepare a l k t)) Z (2*M) ∧
      system (base h t) (amount a c l t) (prepare a l k t) Z = 0 := by
  obtain ⟨M,D,hv⟩ := window hh hk a c l
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hw⟩ := (ht.and (hv.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨Z,hz,he⟩ := hw.solve
  exact ⟨t,M,D,Z,ht,hw,hz,he⟩

#print axioms joint_box
end ADM.Quantum.LatticeChart
