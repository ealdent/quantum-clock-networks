import GowdyVolumeConcentrationPair

/-! # Identifying the real displacement from a continuum of phases -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

open VolumeKernel
open Weyl (phase)
variable {a b B : ℝ} {x : ℕ → ℝ} {L : ℝ → ℂ}

theorem separate (h : ∀ p, phase (p*a) = phase (p*b)) : a = b := by
  by_contra hab
  let p := Real.pi / (a-b)
  have hp : p*a = Real.pi+p*b := by
    have hz : p*(a-b) = Real.pi := div_mul_cancel₀ _ (sub_ne_zero.mpr hab)
    linarith
  have he := h p
  rw [hp,Weyl.phase_add,show phase Real.pi = -1 from Complex.exp_pi_mul_I,neg_one_mul] at he
  have hv : phase (p*b) = 0 := by
    have hr : (2:ℂ) * phase (p*b) = 0 := by
      rw [two_mul]
      exact neg_eq_iff_add_eq_zero.mp he
    exact (mul_eq_zero.mp hr).resolve_left two_ne_zero
  have hz := Weyl.phase_norm (p*b)
  rw [hv,norm_zero] at hz
  exact zero_ne_one hz

theorem unwrap (hb : ∀ᶠ n in atTop, |x n| ≤ B)
    (ht : ∀ p : ℝ, Tendsto (fun n => phase (p*x n)) atTop (𝓝 (L p))) :
    ∃ d, Tendsto x atTop (𝓝 d) ∧ ∀ p, phase (p*d) = L p := by
  have hm : ∀ᶠ n in atTop, x n ∈ Icc (-B) B := hb.mono fun _ h => abs_le.mp h
  have he (d : ℝ) (hd : MapClusterPt d atTop x) (p : ℝ) : phase (p*d) = L p := by
    haveI : (𝓝 d ⊓ Filter.map x atTop).NeBot := hd
    have hc : Continuous (fun y : ℝ => phase (p*y)) := Weyl.phase_cont.comp
      (continuous_const.mul continuous_id)
    have hu := tendsto_map' (g := x) (f := fun y => phase (p*y)) (ht p)
    exact tendsto_nhds_unique ((hc.tendsto d).mono_left
      (inf_le_left (b := Filter.map x atTop))) (hu.mono_left inf_le_right)
  obtain ⟨d,_,hd⟩ := isCompact_Icc.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hm))
  refine ⟨d,isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hm ?_,he d hd⟩
  exact fun c _ h => separate fun p => (he c h p).trans (he d hd p).symm

def Pure (g : Kernel) (d : ℝ → ℝ) : Prop :=
  ∀ t p q, g t p q = phase ((q-p)*d t)

theorem Pure.unique {g : Kernel} {d e : ℝ → ℝ} (hd : Pure g d) (he : Pure g e) : d = e := by
  funext t
  apply separate
  intro p
  simpa only [sub_zero] using (hd t 0 p).symm.trans (he t 0 p)

#print axioms separate
#print axioms unwrap
#print axioms Pure
#print axioms Pure.unique

end ADM.Gowdy.VolumeConcentration
