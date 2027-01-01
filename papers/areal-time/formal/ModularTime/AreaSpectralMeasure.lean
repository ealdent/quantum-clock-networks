import ModularTime.AreaSpectralPower

/-! Countably many spectral components and finitely many bins.
The contractivity and first-weight assumptions are needed only on
finite superpositions. The measurement maps can mix every component. -/
noncomputable section
namespace ModularTime.Gowdy.Transfer
open Real Set MeasureTheory Filter Finset Topology
set_option maxHeartbeats 1100000

variable {I J G H : Type*} [Fintype J] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {v : I → G} {ψ : G} {l : I → ℝ}
    {w : J → ℝ} {a b : ℝ} {M : J → G →L[ℝ] H}

def restrictTo (s : Finset I) (v : I → G) (M : J → G →L[ℝ] H) :
    (I → ℝ) →ₗ[ℝ] (J → H) where
  toFun f j := M j (∑ i ∈ s, f i • v i)
  map_add' f g := by
    funext j
    simp only [Pi.add_apply, add_smul, sum_add_distrib, map_add]
  map_smul' c f := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, ← smul_sum, map_smul]

theorem measurement (ha : a ∈ Icc (0:ℝ) 1) (hl : ∀ i, 0 ≤ l i) (hw : ∀ j, 0 ≤ w j)
    (hv : HasSum v ψ) (he : HasSum (fun i => l i ^ a * ‖v i‖^2) b)
    (hu : ∀ s : Finset I, ∀ f : I → ℝ, ∑ j, ‖M j (∑ i ∈ s, f i • v i)‖^2 ≤
        ∑ i ∈ s, f i^2*‖v i‖^2)
    (hq : ∀ s : Finset I, ∀ f : I → ℝ, ∑ j, w j * ‖M j (∑ i ∈ s, f i • v i)‖^2 ≤
        ∑ i ∈ s, l i*f i^2*‖v i‖^2) :
    ∑ j, w j ^ a * ‖M j ψ‖^2 ≤ b := by
  have hf (s : Finset I) :
      ∑ j, w j ^ a * ‖M j (∑ i ∈ s, v i)‖^2 ≤ ∑ i ∈ s, l i ^ a * ‖v i‖^2 := by
    have h := fractional (T:=restrictTo s v M) (m:=fun i => ‖v i‖^2)
      ha hl hw (hu s) (hq s)
    simpa [restrictTo] using h
  have hψ : Tendsto (fun s : Finset I => ∑ i ∈ s, v i) atTop (𝓝 ψ) := hv
  have hn : Tendsto (fun s : Finset I =>
      ∑ j, w j ^ a * ‖M j (∑ i ∈ s, v i)‖^2) atTop (𝓝 (∑ j, w j ^ a * ‖M j ψ‖^2)) :=
    tendsto_finset_sum _ fun j _ =>
      tendsto_const_nhds.mul ((((M j).continuous.tendsto ψ).comp hψ).norm.pow 2)
  exact le_of_tendsto_of_tendsto hn he (Eventually.of_forall hf)

end ModularTime.Gowdy.Transfer
