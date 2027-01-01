import SplitDispWaveAlias

/-! # Exact orthogonality of the sampled axial sine and cosine modes -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit TorusSpace Finset SplitADM Repeat Real
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

theorem mean_pair (n : ℕ) (k l : ℤ) (δ ε : ℝ) :
    mean n (cosMode n k δ * cosMode n l ε) =
      ((if ((n+1:ℕ):ℤ) ∣ k-l then cos (δ-ε) else 0) +
       (if ((n+1:ℕ):ℤ) ∣ k+l then cos (δ+ε) else 0)) / 2 := by
  have he : cosMode n k δ * cosMode n l ε =
      (1/2 : ℝ) • (cosMode n (k-l) (δ-ε) + cosMode n (k+l) (δ+ε)) := by
    funext x
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,cosMode_apply,
      Int.cast_sub,Int.cast_add]
    rw [show ((k:ℝ) - l) * node n x 0 + (δ - ε) =
        ((k:ℝ) * node n x 0 + δ) - ((l:ℝ) * node n x 0 + ε) by ring,
      show ((k:ℝ) + l) * node n x 0 + (δ + ε) =
        ((k:ℝ) * node n x 0 + δ) + ((l:ℝ) * node n x 0 + ε) by ring,
      cos_sub,cos_add ((k:ℝ) * node n x 0 + δ) ((l:ℝ) * node n x 0 + ε)]
    ring
  rw [he,map_smul,map_add,smul_eq_mul,mean_cosMode,mean_cosMode]
  ring

theorem modes_orthogonal {l : ℤ} (hm : ¬ (((n+1:ℕ):ℤ) ∣ k-l))
    (hp : ¬ (((n+1:ℕ):ℤ) ∣ k+l)) (δ ε : ℝ) :
    mean n (cosMode n k δ * cosMode n l ε) = 0 := by
  rw [mean_pair,if_neg hm,if_neg hp,zero_add,zero_div]

theorem phase_pair (hk : Nonalias n k) (δ ε : ℝ) :
    mean n (cosMode n k δ * cosMode n k ε) = cos (δ-ε) / 2 := by
  rw [mean_pair,sub_self,if_pos (dvd_zero _),←two_mul,if_neg hk,add_zero]

theorem mean_cos_sq (hk : Nonalias n k) (δ : ℝ) :
    mean n (cosMode n k δ ^ 2) = 1/2 := by
  rw [sq,phase_pair hk,sub_self,cos_zero]

theorem mean_sin_sq (hk : Nonalias n k) (δ : ℝ) :
    mean n (sinMode n k δ ^ 2) = 1/2 :=
  mean_cos_sq hk _

theorem mean_cos_sin (hk : Nonalias n k) (δ : ℝ) :
    mean n (cosMode n k δ * sinMode n k δ) = 0 := by
  rw [sinMode,phase_pair hk,sub_sub_cancel,cos_pi_div_two,zero_div]

#print axioms mean_pair
#print axioms modes_orthogonal
#print axioms phase_pair
#print axioms mean_cos_sq
#print axioms mean_sin_sq
#print axioms mean_cos_sin
end ADM.Split.Dispersion
