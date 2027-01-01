import NormalForceReadout

/-! # A pure gravitational obstruction from the force and initial positions -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
open Erase
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {ρ : Positions D} {K : Op D} {M : L → Op D} {Y : R → Op D} {a : L}
  {j : D →ₗ[ℂ] E}

theorem ForceData.no_state (d : ForceData ρ K M a) (y : VolumeReadout ρ K Y)
    (k : Sym j K) (m : ∀ p, Probe p → Sym j (M p)) (q : ∀ f, Sym j (Y f))
    {s : ℕ} (o : OrderBound j (fun n => Y (mode n)) s)
    {x : D} (hx : ‖j x‖ = 1) : False := by
  obtain ⟨F,hF,b⟩ := d.gradient k m
  have h := (k.move b).scale (((-8/3:ℝ):ℂ)) (Complex.conj_ofReal _)
  obtain ⟨f,hf⟩ := no_smooth_momentum h (fun n => q (mode n)) (y.heat hF) o hx
  exact hf ⟨_,(k.move (q f)).scale (((-32/3:ℝ):ℂ)) (Complex.conj_ofReal _),
    fun n _ => y.momentum f n⟩

theorem ForceData.trivial (d : ForceData ρ K M a) (y : VolumeReadout ρ K Y)
    (k : Sym j K) (m : ∀ p, Probe p → Sym j (M p)) (q : ∀ f, Sym j (Y f))
    (order : ∀ x n, ‖j (Y (mode n) x)‖ ≤ ‖j (Y 1 x)‖) :
    j = 0 := by
  have o : OrderBound j (fun n => Y (mode n)) 0 := by
    intro x
    exact ⟨‖j (Y 1 x)‖,fun n _ => by simpa only [pow_zero,mul_one] using order x n⟩
  ext x
  change j x = 0
  by_contra ne
  apply d.no_state y k m q o (x := ((‖j x‖:ℂ)⁻¹) • x)
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
#print axioms ForceData.no_state
#print axioms ForceData.trivial
end ADM.Quantum.NormalField
