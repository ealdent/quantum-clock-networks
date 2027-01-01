import SliceWeylLocal

/-! # Particle cuts on the Hilbert space without zero-frequency slots -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bounded
open Filter Set
open WaveSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {N n : ℕ} {a b : Mode → ℂ} {x : Core}

/-- Support through the N-particle sector, with unrestricted frequency. -/
def Below (N : ℕ) (x : Core) : Prop := Particles.Below N (incl (embed x))

theorem Below.mono (hx : Below n x) (hn : n ≤ N) : Below N x :=
  fun μ hμ => hx μ (lt_of_le_of_lt hn hμ)

theorem has_cap (x : Core) : ∃ N, Below N x := Particles.below (vector x)

theorem ground_below : Below 0 ground := by
  intro μ hμ
  change Particles.j (Particles.ket 0) μ = 0
  rw [Particles.ket_coeff,if_neg (by intro e; simp [e] at hμ)]

private def clipped (N : ℕ) (v : Space) : H := by
  let f : Occ → ℂ := fun μ => if μ.card ≤ N then incl v μ else 0
  have hs : Summable (fun μ => ‖f μ‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
      (Particles.mass_sum (incl v)).summable
    intro μ
    dsimp [f]
    split
    · exact le_rfl
    · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  exact ⟨f,memℓp_gen (by simpa using hs)⟩

private theorem clipped_entry (N : ℕ) (v : Space) (μ : Occ) :
    clipped N v μ = if μ.card ≤ N then incl v μ else 0 := rfl

/-- Orthogonal particle cutoff with codomain in the common invariant core. -/
def project (N : ℕ) : Space →ₗ[ℂ] Core where
  toFun v := ⟨⟨clipped N v, fun μ hz => by
    rw [clipped_entry,show incl v μ = 0 from v.property μ hz,ite_self]⟩,
     show clipped N v ∈ Particles.domain from
       ⟨N,fun μ hμ => by rw [clipped_entry,if_neg (not_le.mpr hμ)]⟩⟩
  map_add' v w := by
    apply embed.injective
    apply incl.injective
    change clipped N (v+w) = clipped N v + clipped N w
    refine lp.ext (funext fun μ => ?_)
    rw [lp.coeFn_add,Pi.add_apply,clipped_entry,clipped_entry,clipped_entry,
      map_add,lp.coeFn_add,Pi.add_apply]
    split <;> simp
  map_smul' z v := by
    apply embed.injective
    apply incl.injective
    change clipped N (z • v) = incl (embed (z • _))
    rw [map_smul,map_smul]
    change _ = z • clipped N v
    refine lp.ext (funext fun μ => ?_)
    rw [lp.coeFn_smul,Pi.smul_apply,clipped_entry,clipped_entry,
      map_smul,lp.coeFn_smul,Pi.smul_apply]
    split <;> simp

theorem project_entry (N : ℕ) (v : Space) (μ : Occ) :
    incl (embed (project N v)) μ = if μ.card ≤ N then incl v μ else 0 := rfl

theorem project_below (N : ℕ) (v : Space) : Below N (project N v) :=
  fun μ hμ => by rw [project_entry,if_neg (not_le.mpr hμ)]

theorem project_fixed (hx : Below N x) : project N (embed x) = x := by
  apply embed.injective
  apply incl.injective
  refine lp.ext (funext fun μ => ?_)
  rw [project_entry]
  split
  · rfl
  · exact (hx μ (lt_of_not_ge ‹_›)).symm

theorem project_norm (N : ℕ) (v : Space) : ‖embed (project N v)‖ ≤ ‖v‖ := by
  rw [← incl.norm_map (embed _),← incl.norm_map v,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine hasSum_le (fun μ => ?_) (Particles.mass_sum _) (Particles.mass_sum _)
  rw [project_entry]
  split
  · exact le_rfl
  · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

theorem project_sym (N : ℕ) (v w : Space) :
    ⟪embed (project N v),w⟫_ℂ = ⟪v,embed (project N w)⟫_ℂ := by
  rw [← incl.inner_map_map (embed _),← incl.inner_map_map v]
  refine (lp.hasSum_inner (𝕜:=ℂ) _ _).unique
    ((lp.hasSum_inner (𝕜:=ℂ) _ _).congr_fun fun μ => ?_)
  rw [project_entry,project_entry]
  split <;> simp

theorem project_move (N : ℕ) (t : ℝ) (y : X) (v : Space) :
    project N (flow (-t) (spatial y v)) = translate t y (project N v) := by
  apply embed.injective
  apply incl.injective
  change _ = incl (flow (-t) (spatial y (embed (project N v))))
  refine lp.ext (funext fun μ => ?_)
  rw [project_entry,flow_apply,evolution_coeff,spatial_apply,space_entry,
    flow_apply,evolution_coeff,spatial_apply,space_entry,project_entry]
  split <;> simp

#print axioms has_cap
#print axioms project_fixed
#print axioms project_norm
#print axioms project_sym
#print axioms project_move
end ADM.Slice.Tidal.Fock.Bounded
