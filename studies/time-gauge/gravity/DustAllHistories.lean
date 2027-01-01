import DustAllData
import DustFullDynamics

/-!
# Convergent uniform histories for the entire spatial kernel

The formal field and dust equations and the strong time evolution share
the same coefficients. The uniform sums of joint solutions approximate
every strong solution uniformly over all readings. No convergence for a
general nonconstant clock profile is used.
-/

noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustEnergy Filter
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

variable (u : Interaction) (Λ : ℝ) (B : Band)

/-- A joint solution and its uniform sum, with the properties of the
actual reduced ADM operator in the chosen completion. -/
structure Recovered (q : R → ℕ → Wave) (p : spatialKernel) : Prop where
  joint : Solution u Λ q
  initial : q 0 0 = p.val
  spatial : ∀ (t : ℝ) (n : ℕ), q (constR R t) n ∈ spatialKernel
  sum : ∀ t : ℝ, HasSum (fun n => (decomposition u Λ).encode B
      ⟨q (constR R t) n, spatial t n⟩)
      ((decomposition u Λ).evolve B t ((decomposition u Λ).encode B p))
  dynamics : (decomposition u Λ).FullDynamics B
  fixed_profile : p ≠ 0 → ∀ T : R,
    (∀ n, q T n ∈ spatialKernel) ↔ ∃ t : ℝ, T = constR R t

theorem all_histories (p : spatialKernel) :
    Recovered u Λ B (fun T => history u Λ T p.val) p where
  joint := history_solution u Λ p
  initial := history_zero u Λ 0 p.val
  spatial := uniform_spatial u Λ p
  sum := uniform_sum u Λ B p
  dynamics := (decomposition u Λ).full_dynamics B
  fixed_profile hp T := history_spatial_iff_const u Λ T p.property
    (fun h => hp (Subtype.ext h))

variable {u Λ} {q : R → ℕ → Wave} {p : spatialKernel}

theorem Solution.recovered (h : Solution u Λ q) : Recovered u Λ B q h.datum where
  joint := h
  initial := rfl
  spatial := h.uniform_spatial
  sum := h.uniform_sum B
  dynamics := (decomposition u Λ).full_dynamics B
  fixed_profile hp T := h.spatial_iff_const T (fun e => hp (Subtype.ext e))

theorem Solution.all_histories (h : Solution u Λ q) :
    ∃! p : spatialKernel, Recovered u Λ B q p :=
  ⟨h.datum, h.recovered B, fun _ hx => Subtype.ext hx.initial.symm⟩

theorem recovered_iff : Recovered u Λ B q p ↔ q = (fun T => history u Λ T p.val) := by
  constructor
  · intro a
    exact (a.joint.datum_unique p).mpr (Subtype.ext a.initial)
  · rintro rfl
    exact all_histories u Λ B p

/-- The actual sum of the encoded coefficients of the supplied joint solution. -/
def Solution.summed (h : Solution u Λ q) (t : ℝ) :=
  ∑' n, (decomposition u Λ).encode B ⟨q (constR R t) n, h.uniform_spatial t n⟩

theorem Recovered.summed_eq (a : Recovered u Λ B q p) (t : ℝ) :
    a.joint.summed B t = (decomposition u Λ).evolve B t ((decomposition u Λ).encode B p) :=
  (a.sum t).tsum_eq

theorem Recovered.strong (a : Recovered u Λ B q p)
    (f : ℝ → (decomposition u Λ).Space B) :
    (decomposition u Λ).Solution B f ∧ f 0 = (decomposition u Λ).encode B p ↔
      f = a.joint.summed B := by
  rw [a.dynamics.strong, funext (a.summed_eq B)]

theorem Recovered.positive (a : Recovered u Λ B q p) (hp : p ≠ 0) (t : ℝ) :
    0 < (⟪a.joint.summed B t, a.joint.summed B t⟫_ℂ).re := by
  have nz : (decomposition u Λ).encode B p ≠ 0 := fun e =>
    hp (a.dynamics.injective (e.trans (map_zero _).symm))
  change 0 < RCLike.re ⟪a.joint.summed B t, a.joint.summed B t⟫_ℂ
  rw [a.summed_eq B, inner_self_eq_norm_sq, DustEnergy.Towers.evolve_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr nz)

theorem Recovered.separate (a : Recovered u Λ B q p) (hp : p ≠ 0)
    {s t : ℝ} (hst : s ≠ t) :
    ¬ ∃ z : ℂ, a.joint.summed B s = z • a.joint.summed B t := by
  have nz : (decomposition u Λ).encode B p ≠ 0 := fun e =>
    hp (a.dynamics.injective (e.trans (map_zero _).symm))
  rw [a.summed_eq B, a.summed_eq B]
  exact a.dynamics.separate _ nz s t hst

/-- Every strong trajectory is approximable by sums of genuine formal
solutions. The same initial approximants work at all real times. -/
theorem limits_of_histories {f : ℝ → (decomposition u Λ).Space B}
    (h : (decomposition u Λ).Solution B f) :
    ∃ seq : ℕ → {q // Solution u Λ q},
      TendstoUniformly (fun n => (seq n).property.summed B) f atTop := by
  obtain ⟨s,hs⟩ := (decomposition u Λ).uniform_approximants B h
  refine ⟨fun n => ⟨_, (all_histories u Λ B (s n)).joint⟩, ?_⟩
  have e (n : ℕ) : (all_histories u Λ B (s n)).joint.summed B =
      fun t => (decomposition u Λ).evolve B t ((decomposition u Λ).encode B (s n)) :=
    funext ((all_histories u Λ B (s n)).summed_eq B)
  change TendstoUniformly (fun n => (all_histories u Λ B (s n)).joint.summed B) f atTop
  simp only [e]
  exact hs

#print axioms all_histories
#print axioms Solution.recovered
#print axioms Solution.all_histories
#print axioms recovered_iff
#print axioms Recovered.summed_eq
#print axioms Recovered.strong
#print axioms Recovered.positive
#print axioms Recovered.separate
#print axioms limits_of_histories
end ADM.Quantum.Dust
