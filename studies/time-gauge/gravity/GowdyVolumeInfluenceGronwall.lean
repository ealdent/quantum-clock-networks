import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Ring

/-! # A norm comparison with point-dependent frames

The scalar norm along the whole interval can be realized by different
vector functions at different points. This permits the Hamiltonian
used for the local unitary rotation to be frozen at each point.
-/
noncomputable section
namespace ADM.Gowdy.VolumeInfluence
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800



/-- A Grönwall estimate valid for either time orientation, using only
a local derivative of a norm-preserving lift at each point. -/
theorem local_gronwall {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a b L B : ℝ} {φ : ℝ → ℝ}
    (hl : ∀ r ∈ uIcc a b, ∃ (g : ℝ → D) (w : D),
      (∀ t, ‖g t‖ = φ t) ∧ HasDerivAt g w r ∧ ‖w‖ ≤ L * φ r)
    (hB : φ b ≤ B) : φ a ≤ B * Real.exp (L * |b - a|) := by
  let τ : ℝ → ℝ := fun u => u * (a-b) + b
  have hτ (u : ℝ) : HasDerivAt τ (a-b) u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (a-b)).add_const b
  have hm {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : τ u ∈ uIcc a b := by
    simpa only [AffineMap.lineMap_apply_module',smul_eq_mul] using
      (convex_uIcc a b).lineMap_mem right_mem_uIcc left_mem_uIcc hu
  let K := L * |b-a|
  have lift (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      ∃ (f : ℝ → D) (v : D), (∀ z, ‖f z‖ = φ (τ z)) ∧
        HasDerivAt f v u ∧ ‖v‖ ≤ K * φ (τ u) := by
    obtain ⟨g,w,he,hd,hw⟩ := hl (τ u) (hm hu)
    refine ⟨g ∘ τ, (a-b) • w, fun z => he (τ z), hd.scomp u (hτ u), ?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm a b]
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_eq
      (show |b-a| * (L * φ (τ u)) = K * φ (τ u) by unfold K; ring)
  have h : φ (τ 1) ≤ gronwallBound B K 0 (1-0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le
      (f := fun t => φ (τ t)) (f' := fun t => K * φ (τ t))
      (a := 0) (b := 1) ?_ ?_ ?_ ?_ 1 (right_mem_Icc.mpr zero_le_one)
    · intro u hu
      obtain ⟨f,v,he,hd,_⟩ := lift u hu
      have hfe : (fun t => φ (τ t)) = fun t => ‖f t‖ := funext fun t => (he t).symm
      rw [hfe]
      exact hd.continuousAt.norm.continuousWithinAt
    · intro u hu r hr
      obtain ⟨f,v,he,hd,hv⟩ := lift u (Ico_subset_Icc_self hu)
      have h := (hd.hasDerivWithinAt (s := Ici u)).liminf_right_slope_norm_le
        (lt_of_le_of_lt hv hr)
      simpa only [he] using h
    · simpa only [τ,zero_mul,zero_add] using hB
    · intro u _
      exact le_of_eq (add_zero _).symm
  simpa only [τ,one_mul,sub_add_cancel,gronwallBound_ε0,sub_zero,mul_one] using h

#print axioms local_gronwall

end ADM.Gowdy.VolumeInfluence
