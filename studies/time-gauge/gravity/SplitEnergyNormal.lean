import SplitEnergyVacuum
import SplitNormal

/-! # Diverging normal images and a divergent nested bracket with a number test -/
noncomputable section
namespace ADM.Split.W
open SplitLimit SplitWick TorusSpace Filter SplitADM
open scoped Topology InnerProductSpace
open Wave.Cube (Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {f : R} {v : Domain.States} {A : ℕ → Grid.Op Frequency Slot}

/-- For every symmetric regulator with the same limiting form. -/
theorem normal_divergence (hf : f ≠ 0) (hv : v ≠ 0)
    (ha : Wave.Converges A (form (normal f))) (hs : Energy.Symmetric A) :
    Tendsto (fun j => Real.sqrt (Energy.mass (A j v))) atTop atTop ∧
    Tendsto (fun j => Energy.variance (A j) v) atTop atTop ∧
    Tendsto (fun j => (Grid.gram v ((A j * A j) v)).re) atTop atTop :=
  ⟨Energy.norm_escape ha (normal_unbounded hf hv),
   Energy.variance_escape ha (normal_unbounded hf hv) hv,
   Energy.square_escape ha (normal_unbounded hf hv) hs⟩

theorem normal_grid_divergence (hf : f ≠ 0) (hv : v ≠ 0) :
    Tendsto (fun j => Real.sqrt (Energy.mass (action (normal f) j v))) atTop atTop ∧
    Tendsto (fun j => Energy.variance (action (normal f) j) v) atTop atTop ∧
    Tendsto (fun j => (Grid.gram v ((action (normal f) j * action (normal f) j) v)).re)
      atTop atTop :=
  normal_divergence hf hv (converges _) (symmetric _)

theorem normal_no_vector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Domain.States → H) (hι : ∀ u w, ⟪ι u,ι w⟫_ℂ = Grid.gram u w)
    (hf : f ≠ 0) (hv : v ≠ 0) (ha : Wave.Converges A (form (normal f)))
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (w : H) :
    (¬ (∀ u, Tendsto (fun j => ⟪ι u,ι (A (p j) v)⟫_ℂ) atTop (𝓝 ⟪ι u,w⟫_ℂ))) ∧
    ¬ Tendsto (fun j => ι (A (p j) v)) atTop (𝓝 w) :=
  ⟨Energy.no_weak ι hι ha (normal_unbounded hf hv) hp w,
    Energy.no_strong ι hι ha (normal_unbounded hf hv) hp w⟩

def numberTree (f : R) : SplitLimit.Tree Slot :=
  .fork (C f) (.fork (C f) (.leaf (probeNumber Slot)))

/-- The ordinary commutator diverges negatively for arbitrary symmetric normal regulators.
Here only the number test comes from the specific lattice. -/
theorem normal_number_escape (hf : f ≠ 0) (ha : Wave.Converges A (form (normal f)))
    (hs : Energy.Symmetric A) :
    Tendsto (fun j => (Grid.gram 1 (Energy.double (A j) (action (probeNumber Slot) j) 1)).re)
      atTop atBot := number_divergence ha (normal_unbounded hf one_ne_zero) hs

/-- The two Dirac factors reverse the sign. The target vanishes already at each cutoff. -/
theorem number_failure (hf : f ≠ 0) :
    Tendsto (fun j => (Grid.gram 1 (quantum j (numberTree f) 1)).re) atTop atTop ∧
    (∀ n, Grid.gram 1 ((model n (numberTree f)).wick (system n Slot) 1) = 0) ∧
    (∀ j, Grid.gram 1 (action (numberTree f).expansion j 1) = 0) ∧
    form (numberTree f).expansion 1 1 = 0 := by
  refine ⟨?_,fun n => normal_model_vacuum n f _,fun j => normal_target_vacuum f _ j,
    normal_form_vacuum f _⟩
  have hh := normal_number_escape hf (converges _) (symmetric _)
  refine (tendsto_neg_atBot_atTop.comp hh).congr' ?_
  refine Eventually.of_forall fun j => ?_
  dsimp only
  rw [numberTree,C,quantum,quantum,quantum,quantum,Energy.divided,LinearMap.neg_apply,
    ← neg_one_smul ℂ,Grid.gram_smul_right,neg_one_mul,Complex.neg_re]
  rfl

theorem number_no_limit (hf : f ≠ 0) (B : Wave.Form Frequency Slot) :
    ¬ Wave.Converges (fun j => quantum j (numberTree f)) B := by
  intro hb
  exact not_tendsto_nhds_of_tendsto_atTop (number_failure hf).1 (B 1 1).re
    ((Complex.continuous_re.tendsto _).comp (hb 1 1))

theorem number_not_safe (hf : f ≠ 0) : ¬ Safe (numberTree f) :=
  fun h => number_no_limit hf _ h.inside

#print axioms normal_divergence
#print axioms normal_grid_divergence
#print axioms normal_no_vector
#print axioms numberTree
#print axioms normal_number_escape
#print axioms number_failure
#print axioms number_no_limit
#print axioms number_not_safe
end ADM.Split.W
