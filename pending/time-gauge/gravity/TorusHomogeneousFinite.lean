import TorusHomogeneousTrajectory

/-! # Exact compatibility with every wave cutoff -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
variable {ε : ℝ} {γ : ℝ → State}

theorem projected_field (hd : Ball s u.t d) (hp : Pure d) (S : Finset Site) :
    u.flow S (project S d) = project S (field u d) := by
  have h : Pure (field u d) := pure_lift _
  have he : project S (field u d) =
      ((field u d).1,((field u d).2.1.1,0),((field u d).2.2.1,0)) := by
    change ((field u d).1,((field u d).2.1.1,finiteModes S (field u d).2.1.2),
      ((field u d).2.2.1,finiteModes S (field u d).2.2.2)) = _
    rw [h.1,h.2,map_zero]
  have hw (i : ↥S) (a : Fin 2) :
      (u.flow S (project S d)).2.1.2 i a = 0 ∧ (u.flow S (project S d)).2.2.2 i a = 0 := by
    have hr := u.retained hd i.val a i.property
    rw [hp.truncate] at hr
    have hz := wave_zero u hd hp (idx i.val a)
    exact ⟨hr.1.trans hz.1,hr.2.trans hz.2⟩
  have hs (j : Fin 5) := Smooth.retained_shear hd j S
  simp only [hp.truncate] at hs
  have hF := (field_rate hd hp).shear
  rw [he]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · exact funext fun j => (hs j).1.trans (hF j).1.symm
  · exact funext fun i => funext fun a => (hw i a).1
  · exact funext fun j => (hs j).2.trans (hF j).2.symm
  · exact funext fun i => funext fun a => (hw i a).2

/-- The projected trajectory solves the actual restricted Hamiltonian
equations for every cutoff, without an error term. -/
theorem Trajectory.finite (h : Trajectory u d ε γ) (S : Finset Site)
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (fun y => project S (γ y)) (u.flow S (project S (γ t))) t := by
  rw [projected_field (h.inside t ht) (h.pure t ht) S]
  exact (project S).hasFDerivAt.comp_hasDerivAt t (h.ode t ht)

#print axioms projected_field
#print axioms Trajectory.finite


/-- A competing finite solution can leave the atlas ball. Equality persists
on any connected open overlap where it obeys the same Hamilton equations. -/
theorem Trajectory.finite_unique (h : Trajectory u d ε γ) (S : Finset Site)
    {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J) (hs : 0 ∈ J)
    (hj : J ⊆ Ioo (-ε) ε) {η : ℝ → Input S}
    (hi : η 0 = project S d)
    (he : ∀ t ∈ J, HasDerivAt η (u.flow S (η t)) t) :
    EqOn (fun t => project S (γ t)) η J := by
  let x := fun t => project S (γ t)
  have hf (t : ℝ) (ht : t ∈ J) : HasDerivAt x (u.flow S (x t)) t := h.finite S (hj ht)
  have hloc (t : ℝ) (ht : t ∈ J) : ∀ᶠ y in 𝓝[J] t, x t = η t ↔ x y = η y := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases hz : x t = η t
    · have hC : ContDiffAt ℝ ∞ (u.flow S) (x t) := by
        apply TorusModuli.Response.canonicalField_smooth
        exact (u.analytic_H ((h.inside t (hj ht)).truncate S)).contDiffAt.comp
          (x t) (includeFinite S).contDiff.contDiffAt
      obtain ⟨K,W,hW,hL⟩ :=
        (hC.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
      have hm := eventually_mem_set.mpr (ho.mem_nhds ht)
      have hu : x =ᶠ[𝓝 t] η := by
        refine ODE_solution_unique_of_eventually (v := fun _ => u.flow S)
          (s := fun _ => W) (Eventually.of_forall fun _ => hL)
          ((hm.mono hf).and ?_) ((hm.mono he).and ?_) hz
        · exact (hf t ht).continuousAt.preimage_mem_nhds hW
        · rw [hz] at hW
          exact (he t ht).continuousAt.preimage_mem_nhds hW
      exact hu.mono fun _ hy => iff_of_true hz hy
    · have hne := ((hf t ht).continuousAt.sub (he t ht).continuousAt).eventually_ne
        (sub_ne_zero.mpr hz)
      exact hne.mono fun _ hy => iff_of_false hz (sub_ne_zero.mp hy)
  intro t ht
  exact (hc.induction₂ (fun a b => x a = η a ↔ x b = η b) hloc
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ he => he.symm) hs ht).mp
      (by simp only [x,h.initial,hi])

/-- Uniqueness among homogeneous solutions expressed using the infinite
Hamilton equations. Only differentiability in the state space is needed. -/
theorem Trajectory.unique_pure (h : Trajectory u d ε γ)
    {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J) (hs : 0 ∈ J)
    (hj : J ⊆ Ioo (-ε) ε) {η : ℝ → State} (hi : η 0 = d)
    (hb : ∀ t ∈ J, Ball s u.t (η t)) (hp : ∀ t ∈ J, Pure (η t))
    (he : ∀ t ∈ J, ∃ v, HasDerivAt η v t ∧ Rate u (η t) v) :
    EqOn γ η J := by
  have hη (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun y => project ∅ (η y))
      (u.flow ∅ (project ∅ (η t))) t := by
    obtain ⟨v,hv,hr⟩ := he t ht
    have hF := field_rate (hb t ht) (hp t ht)
    have hproj : project ∅ v = project ∅ (field u (η t)) := by
      rw [project_apply,project_apply]
      refine Prod.ext (hr.scale.trans hF.scale.symm) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      · exact funext fun j => (hr.shear j).1.trans (hF.shear j).1.symm
      · exact funext fun i => False.elim (Finset.notMem_empty _ i.property)
      · exact funext fun j => (hr.shear j).2.trans (hF.shear j).2.symm
      · exact funext fun i => False.elim (Finset.notMem_empty _ i.property)
    rw [projected_field (hb t ht) (hp t ht),← hproj]
    exact (project ∅).hasFDerivAt.comp_hasDerivAt t hv
  have h₀ := h.finite_unique ∅ ho hc hs hj (η := fun t => project ∅ (η t))
    (congrArg (project ∅) hi) hη
  intro t ht
  have h' : cutoff ∅ (γ t) = cutoff ∅ (η t) := congrArg (includeFinite ∅) (h₀ ht)
  rwa [(h.pure t (hj ht)).truncate,(hp t ht).truncate] at h'

#print axioms Trajectory.finite_unique
#print axioms Trajectory.unique_pure

end ADM.Quantum.TorusAtlas.Homogeneous
