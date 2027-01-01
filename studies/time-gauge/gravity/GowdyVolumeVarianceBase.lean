import GowdyVolumeTrial

/-! # One-site projection onto the two-field tent

Each fibre of the configuration space at a fixed exterior configuration
carries the same rank-one projection. Its matrix divides the product of
the two real amplitudes by the squared norm of the one-site vector. -/

noncomputable section
namespace ADM.Gowdy.VolumeVariance
open VolumeRotor VolumeGraph VolumeTrial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

def normalizer (m : ℕ) [NeZero m] (δ η : ℝ) : ℝ :=
  ∑ u : ZMod m × ZMod m, profile δ η u ^ 2

theorem profile_zero (m : ℕ) (δ η : ℝ) :
    profile δ η (0 : ZMod m × ZMod m) = 4 := by
  change tent δ (0 : ZMod m) * tent η (0 : ZMod m) = 4
  rw [tent_zero,tent_zero]
  norm_num

theorem normalizer_pos (m : ℕ) [NeZero m] (δ η : ℝ) :
    0 < normalizer m δ η := by
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0,Finset.mem_univ _,?_⟩
  rw [profile_zero]
  norm_num

variable {N m : ℕ} [NeZero N] [NeZero m]

def entry (δ η : ℝ) (a b : ZMod m × ZMod m) : ℂ :=
  ((profile δ η a * profile δ η b / normalizer m δ η : ℝ) : ℂ)

theorem entry_conj (δ η : ℝ) (a b : ZMod m × ZMod m) :
    conj (entry δ η a b) = entry δ η b a := by
  rw [entry,entry,Complex.conj_ofReal,mul_comm]

theorem entry_profile (δ η : ℝ) (a : ZMod m × ZMod m) (w : ℂ) :
    (∑ u : ZMod m × ZMod m, entry δ η a u * ((profile δ η u : ℂ) * w)) =
      (profile δ η a : ℂ) * w := by
  have hn : (normalizer m δ η : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (normalizer_pos m δ η).ne'
  calc
    _ = (profile δ η a : ℂ) * w / (normalizer m δ η : ℂ) *
        (∑ u : ZMod m × ZMod m, (profile δ η u : ℂ)^2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [entry,Complex.ofReal_div,Complex.ofReal_mul]
      ring
    _ = _ := by
      have he : (∑ u : ZMod m × ZMod m, (profile δ η u : ℂ)^2) =
          (normalizer m δ η : ℂ) := by
        rw [normalizer,Complex.ofReal_sum]
        simp only [Complex.ofReal_pow]
      rw [he,div_mul_cancel₀ _ hn]

private def projectLinear (δ η : ℝ) (i : ZMod N) : Space N m →ₗ[ℂ] Space N m where
  toFun x := WithLp.toLp 2 fun c => ∑ u : ZMod m × ZMod m,
    entry δ η (c i) u * x (Function.update c i u)
  map_add' x y := by
    ext c
    simp only [PiLp.toLp_apply,PiLp.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    ext c
    simp only [RingHom.id_apply,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def Q (N m : ℕ) [NeZero N] [NeZero m] (δ η : ℝ) (i : ZMod N) : SiteOp N m :=
  (projectLinear δ η i).toContinuousLinearMap

theorem Q_apply (δ η : ℝ) (i : ZMod N) (x : Space N m) (c : Config N m) :
    Q N m δ η i x c = ∑ u : ZMod m × ZMod m,
      entry δ η (c i) u * x (Function.update c i u) := rfl

#print axioms normalizer
#print axioms profile_zero
#print axioms normalizer_pos
#print axioms entry
#print axioms entry_conj
#print axioms entry_profile
#print axioms Q
#print axioms Q_apply

end ADM.Gowdy.VolumeVariance
