import LatticeQuotientHistory

/-!
An open-box argument for orbit type. Even at a singular level, the
subgroup of spatial translations fixing a characteristic is constant.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

theorem SameOrbit.fixed_iff {x y : Input S} (h : SameOrbit x y) (a : Point) :
    act a x = x ↔ act a y = y := by
  have forward {x y : Input S} (h : SameOrbit x y) (he : act a y = y) : act a x = x := by
    obtain ⟨b,hb⟩ := h
    change x = act b y at hb
    rw [hb,act_comp,add_comm,← act_comp,he]
  exact ⟨forward h.symm, forward h⟩

variable (u : Chart S s c) {U : Set ℝ} {p : ℝ} {γ : ℝ → Input S}

/-- At any interior datum one can compare to a canonical solution with
the same parameter origin, independently of the chosen time offset. -/
theorem Chart.local_representative (hc : IsPreconnected U)
    (hγ : ∀ t ∈ U, UnitCharacteristic u γ t) (hp : p ∈ U) :
    ∃ η : ℝ → Input S, η p = γ p ∧
      (∀ᶠ t in 𝓝 p, Inside s u.t (η t) ∧ HasDerivAt η (canonicalField (-4/c) u.H (η t)) t) ∧
      ∀ᶠ t in 𝓝[U] p, SameOrbit (γ t) (η t) := by
  have h₀ := (hγ p hp).inside
  have hF : ContDiffAt ℝ 1 (canonicalField (-4/c) u.H) (γ p) :=
    (canonicalField_smooth _ (u.smooth_at h₀)).of_le (by simp)
  obtain ⟨ε,hε,A,_,hm,φ,_,ha,hsol,_⟩ := local_ode_family (P:=Inside s u.t) hF h₀.nhds
  let η := fun t => φ (γ p) (t-p)
  let J := Ioo (p-ε) (p+ε)
  have hj : p ∈ J := ⟨sub_lt_self _ hε,lt_add_of_pos_right _ hε⟩
  have he : η p = γ p := by rw [show η p = φ (γ p) (p-p) by rfl,sub_self,ha _ hm]
  have hv (t : ℝ) (ht : t ∈ J) : Inside s u.t (η t) ∧
      HasDerivAt η (canonicalField (-4/c) u.H (η t)) t := by
    have ht' : t-p ∈ Ioo (-ε) ε := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    obtain ⟨hd,hi⟩ := hsol _ hm _ ht'
    exact ⟨hi, hd.comp_sub_const t p⟩
  have hη (t : ℝ) (ht : t ∈ J) : UnitCharacteristic u η t := by
    obtain ⟨hi,hd⟩ := hv t ht
    refine ⟨hd.differentiableAt,hi,?_⟩
    rw [hd.deriv]
    exact ⟨u.characteristic hi,rfl⟩
  have hnear : ∀ᶠ t in 𝓝 p, t ∈ J := isOpen_Ioo.mem_nhds hj
  refine ⟨η,he,hnear.mono hv,?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hnear] with t ht hu
  have hu' := hc.ordConnected.uIcc_subset hp hu
  have hj' := isPreconnected_Ioo.ordConnected.uIcc_subset hj ht
  apply u.orbit_unique isPreconnected_uIcc (fun r hr => hγ r (hu' hr))
    (fun r hr => hη r (hj' hr)) left_mem_uIcc _ t right_mem_uIcc
  rw [he]
  exact SameOrbit.refl _

private theorem fixed_near (hc : IsPreconnected U)
    (hγ : ∀ t ∈ U, UnitCharacteristic u γ t) (hp : p ∈ U) {a : Point}
    (he : act a (γ p) = γ p) :
    ∀ᶠ t in 𝓝[U] p, act a (γ t) = γ t := by
  obtain ⟨η,hp',hη,hcomp⟩ := u.local_representative hc hγ hp
  let ζ := fun r => act a (η r)
  have h₀ : ζ p = η p := by unfold ζ; rw [hp',he]
  have hi := hη.self_of_nhds.1
  have hζ : ∀ᶠ t in 𝓝 p, HasDerivAt ζ (canonicalField (-4/c) u.H (ζ t)) t := by
    have hm : ContinuousAt ζ p :=
      (act a).continuous.continuousAt.comp hη.self_of_nhds.2.continuousAt
    have hv : Inside s u.t (ζ p) := h₀.symm ▸ hi
    filter_upwards [hη,hm.preimage_mem_nhds hv.nhds] with t ht hx
    rw [show ζ t = act a (η t) by rfl,u.field_act a ht.1 hx]
    exact (act a).hasFDerivAt.comp_hasDerivAt t ht.2
  have hq := canonical_germ_unique (u.smooth_at hi) (hη.mono (fun _ h => h.2)) hζ h₀.symm
  filter_upwards [hcomp,hq.filter_mono nhdsWithin_le_nhds] with t ht hu
  exact (ht.fixed_iff a).mpr hu.symm

/-- One and the same stabilizer at all times, including its discrete part. -/
theorem Chart.stabilizer_constant (hc : IsPreconnected U)
    (hγ : ∀ t ∈ U, UnitCharacteristic u γ t) {q : ℝ} (hp : p ∈ U) (hq : q ∈ U)
    (a : Point) : action a (γ p) = γ p ↔ action a (γ q) = γ q := by
  let P := fun t => act a (γ t) = γ t
  have hloc (t : ℝ) (ht : t ∈ U) : ∀ᶠ r in 𝓝[U] t, P t ↔ P r := by
    by_cases h : P t
    · exact (fixed_near u hc hγ ht h).mono fun _ hr => iff_of_true h hr
    · have hg := (hγ t ht).continuousAt
      have hf : ContinuousAt (fun r => act a (γ r)) t := (act a).continuous.continuousAt.comp hg
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact ((hf.sub hg).eventually_ne (sub_ne_zero.mpr h)).mono
        fun _ hr => iff_of_false h (sub_ne_zero.mp hr)
  exact hc.induction₂ (fun x y => P x ↔ P y) hloc
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hp hq

#print axioms Chart.local_representative
#print axioms Chart.stabilizer_constant
end ADM.Quantum.LatticeChart
