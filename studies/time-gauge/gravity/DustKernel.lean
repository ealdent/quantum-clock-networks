import ADMDustPower
import DustHessian
import DustStrict
import DustTowers

/-!
# The entire polynomial kernel of the spatial constraints

The frozen-order filtration is strict for each nonzero prescribed lapse.
At unit lapse the spatial commutator vanishes. Restricting the filtration
gives a basis of iterates on the whole spatial kernel.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (u : Interaction) (Λ : ℝ) (N : R)

/-- Each prescribed nonzero lapse strictly raises the frozen order,
even on backgrounds where its integrated potential is stationary. -/
theorem H_filtration (hN : N ≠ 0) :
    DustEnergy.Filtration (H u Λ N) region.calculus.layer where
  mono := region.locality.layer_mono
  exhaustive := region.locality.exhaust
  base := region.calculus.layer_zero
  step k _ hx := region.locality.single_step _ (differential u Λ N) k hx
  strict k _ hx hy := by
    refine region.locality.single_reduce _ (differential u Λ N) ?_ k hx hy
    intro z
    obtain ⟨a, b, h⟩ := potential_hess_ne_lapse u Λ N z hN
    exact ⟨Resonance.inc a, Resonance.inc b, h⟩

theorem H_injective (hN : N ≠ 0) : Function.Injective (H u Λ N) :=
  (H_filtration u Λ N hN).injective

theorem H_no_eigen (hN : N ≠ 0) (p : Wave) (c : ℂ) (h : H u Λ N p = c • p) :
    p = 0 := by
  have a := H_filtration u Λ N hN
  obtain ⟨n, hn⟩ := a.exhaustive p
  induction n with
  | zero => rwa [a.base] at hn
  | succ n ih =>
    apply ih
    apply a.lower n
    rw [h]
    exact Submodule.smul_mem _ _ hn

theorem H_no_bounded_invariant (hN : N ≠ 0) (W : Submodule ℂ Wave) {k : ℕ}
    (hb : W ≤ region.calculus.layer k) (hi : ∀ p ∈ W, H u Λ N p ∈ W) : W = ⊥ := by
  have a := H_filtration u Λ N hN
  induction k with
  | zero => rw [a.base] at hb; exact bot_unique hb
  | succ k ih => exact ih (fun p hp => a.lower k p (hb (hi p hp)))

theorem H_no_finite_invariant (hN : N ≠ 0) (W : Submodule ℂ Wave)
    (hw : FiniteDimensional ℂ W) (hi : ∀ p ∈ W, H u Λ N p ∈ W) : W = ⊥ := by
  obtain ⟨_, hb⟩ := region.locality.finite_layer W (W.fg_iff_finiteDimensional.mpr hw)
  exact H_no_bounded_invariant u Λ N hN W hb hi

/-- All polynomial waves annihilated by every prescribed spatial shift. -/
def spatialKernel : Submodule ℂ Wave where
  carrier := {p | ∀ X, D X p = 0}
  zero_mem' X := map_zero _
  add_mem' {p q} hp hq X := by rw [map_add, hp, hq, add_zero]
  smul_mem' c p hp X := by rw [map_smul, hp, smul_zero]

theorem mem_spatialKernel {p : Wave} : p ∈ spatialKernel ↔ ∀ X, D X p = 0 := Iff.rfl

/-- The spatial kernel contains the constant wave independently of the
interaction. No positivity or normal constraint is used here. -/
def spatialSeed : spatialKernel :=
  ⟨region.realWave (.lit 1), mem_spatialKernel.mpr fun X =>
    (dustPower_zero (.const 0) 0) ▸ dustPower_spatial (.const 0) 0 X 0⟩

theorem spatialSeed_ne_zero : spatialSeed ≠ 0 := by
  intro h
  have e := congrArg (fun p : spatialKernel => p.val.val (flat 0)) h
  change (region.realWave (.lit 1)).val (flat 0) = 0 at e
  simp [Region.realWave, Domain.wave, Domain.amp] at e

theorem spatial_response {p : Wave} (hp : p ∈ spatialKernel) (X : Vec R) :
    D X (H u Λ N p) = Complex.I • H u Λ (chart.dir X N) p := by
  have e := LinearMap.congr_fun (DH u Λ N X) p
  simpa only [LinearMap.sub_apply, Module.End.mul_apply, mem_spatialKernel.mp hp X,
    map_zero, sub_zero, LinearMap.smul_apply] using e

theorem H_unit_preserves {p : Wave} (hp : p ∈ spatialKernel) : H u Λ 1 p ∈ spatialKernel := by
  apply mem_spatialKernel.mpr
  intro X
  have h : chart.dir X 1 = 0 := by simp [Electric.Chart.dir, Derivation.map_one_eq_zero]
  rw [spatial_response u Λ 1 hp, h, H_zero, LinearMap.zero_apply, smul_zero]

def reducedH : Module.End ℂ spatialKernel :=
  (H u Λ 1).restrict (fun _ hp => H_unit_preserves u Λ hp)

theorem reducedH_apply (p : spatialKernel) :
    (reducedH u Λ p).val = H u Λ 1 p.val := rfl

theorem reducedH_pow_apply (n : ℕ) (p : spatialKernel) :
    ((reducedH u Λ ^ n) p).val = (H u Λ 1 ^ n) p.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, reducedH_apply, ih, pow_succ' (H u Λ 1),
      Module.End.mul_apply]

def spatialLayer (k : ℕ) : Submodule ℂ spatialKernel :=
  (region.calculus.layer k).comap spatialKernel.subtype

theorem reducedH_filtration : DustEnergy.Filtration (W := ↥spatialKernel) (reducedH u Λ) spatialLayer := by
  have a := H_filtration u Λ 1 one_ne_zero
  refine ⟨fun _ _ h _ hp => a.mono h hp, fun p => a.exhaustive p.val, ?_,
    fun k p hp => a.step k p.val hp, fun k p hp h => a.strict k p.val hp h⟩
  apply bot_unique
  intro p hp
  change p.val ∈ region.calculus.layer 0 at hp
  rw [a.base, Submodule.mem_bot] at hp
  rw [Submodule.mem_bot]
  exact Subtype.ext hp

/-- Algebraic decomposition, with no inner product or topology chosen. -/
def decomposition : DustEnergy.Towers (W := ↥spatialKernel) (reducedH u Λ) :=
  (reducedH_filtration u Λ).towers

#print axioms H_filtration
#print axioms H_injective
#print axioms H_no_eigen
#print axioms H_no_bounded_invariant
#print axioms H_no_finite_invariant
#print axioms spatialSeed_ne_zero
#print axioms spatial_response
#print axioms H_unit_preserves
#print axioms reducedH_pow_apply
#print axioms reducedH_filtration
#print axioms decomposition
end ADM.Quantum
