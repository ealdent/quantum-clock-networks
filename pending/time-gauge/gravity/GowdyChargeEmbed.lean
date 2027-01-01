import GowdyChargeEmbedBase
import GowdyVolumeUVChartPair

/-! # Exact two-mode operators on every signed charge sector

These identities concern formal coefficients and time derivatives at
each occupation pair. They require no choice of an operator domain. -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Restriction of the full two-real-mode generator to a signed charge sector. -/
theorem generator_embed (m : ℤ) (k : ℝ) (n : ℕ) (b : ℝ) (x : ℕ → ℂ) :
    ((-Complex.I) • Mode.H k n b) (embed m x) =
      embed m (row m.natAbs (omega k n) b x) := by
  rw [Mode.H_eq, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, number_embed, raise_embed, lower_embed,
    ← embed_sub, ← embed_smul, ← embed_smul, ← embed_add, ← embed_smul]
  apply congrArg (embed m)
  funext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, row]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The two position squares include the vacuum term. -/
theorem position_embed (m : ℤ) (x : ℕ → ℂ) :
    Scale.positionPair (embed m x) =
      embed m (fun j => ((2:ℂ)*j + (m.natAbs:ℂ) + 1)*x j +
        link m.natAbs j * x (j-1) + link m.natAbs (j+1) * x (j+1)) := by
  rw [Scale.positionPair_eq, LinearMap.add_apply, LinearMap.add_apply,
    Module.End.one_apply, number_embed, LinearMap.add_apply, raise_embed, lower_embed,
    ← embed_add, ← embed_add, ← embed_add]
  apply congrArg (embed m)
  funext j
  simp only [Pi.add_apply]
  ring

/-- A radial solution evolves by the full generator on the chosen diagonal
and has zero derivative at all other occupation pairs. -/
theorem embed_evolves (m : ℤ) (k : ℝ) (n : ℕ) (b : ℝ) {x : ℝ → ℕ → ℂ}
    (hx : ∀ j, HasDerivAt (fun t => x t j) (row m.natAbs (omega k n) b (x b) j) b)
    (p : ℕ × ℕ) :
    HasDerivAt (fun t => embed m (x t) p)
      (((-Complex.I) • Mode.H k n b) (embed m (x b)) p) b := by
  rw [generator_embed]
  by_cases hp : (p.1:ℤ) - p.2 = m
  · simp only [embed, if_pos hp]
    exact hx _
  · simp only [embed, if_neg hp]
    exact hasDerivAt_const _ _

theorem embed_evolves_iff (m : ℤ) (k : ℝ) (n : ℕ) (b : ℝ) (x : ℝ → ℕ → ℂ) :
    (∀ p : ℕ × ℕ, HasDerivAt (fun t => embed m (x t) p)
      (((-Complex.I) • Mode.H k n b) (embed m (x b)) p) b) ↔
    ∀ j, HasDerivAt (fun t => x t j) (row m.natAbs (omega k n) b (x b) j) b := by
  refine ⟨fun h j => ?_, fun hx => embed_evolves m k n b hx⟩
  simpa only [generator_embed, embed_apply] using h (j + m.toNat, j + (-m).toNat)

#print axioms generator_embed
#print axioms position_embed
#print axioms embed_evolves
#print axioms embed_evolves_iff

end ADM.Gowdy.VolumeUV.Charged
