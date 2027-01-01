import SliceWeylReserveEnergy

/-! # Vanishing extra energy at fixed occupation and the first recoil coefficient -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Filter WaveSharp
open Scalar (omega)
open scoped Real Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

private def delta (R : ℕ) (x : ℝ) : ℝ := Real.sqrt ((R:ℝ)^2+x^2) - R

private theorem delta_pos (R : ℕ) (x : ℝ) : 0 ≤ delta R x := by
  apply sub_nonneg.mpr
  calc
    (R:ℝ) = Real.sqrt ((R:ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem delta_identity (R : ℕ) (x : ℝ) :
    2 * (R:ℝ) * delta R x + (delta R x)^2 = x^2 := by
  unfold delta
  nlinarith [Real.sq_sqrt (show 0 ≤ (R:ℝ)^2 + x^2 by positivity)]

private theorem delta_bound {R : ℕ} (hr : 0 < R) (x : ℝ) :
    delta R x ≤ x^2 / (2*(R:ℝ)) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [delta_identity R x,sq_nonneg (delta R x)]

theorem bill_nonneg (R : ℕ) (P : Momentum) : 0 ≤ bill R P :=
  Finset.sum_nonneg (fun i _ => delta_pos R (P i))

theorem bill_bound {R : ℕ} (hr : 0 < R) (P : Momentum) :
    bill R P ≤ (∑ i, (P i:ℝ)^2) / (2*(R:ℝ)) := by
  rw [bill,Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => delta_bound hr (P i)

theorem cost_nonneg (R : ℕ) (μ : Occ) :
    0 ≤ total (encode R μ) - total μ - 6*(R:ℝ) := by
  have hl : (R:ℝ) ≤ level R μ := by exact_mod_cast (le_max_left R (size μ+1))
  rw [encode_total]
  linarith only [hl,bill_nonneg (level R μ) (charge μ)]

theorem cost_bound {R : ℕ} {μ : Occ} (hr : size μ < R) :
    0 ≤ total (encode R μ) - total μ - 6*(R:ℝ) ∧
    total (encode R μ) - total μ - 6*(R:ℝ) ≤
      (∑ i, (charge μ i:ℝ)^2) / (2*(R:ℝ)) := by
  rw [encode_total_of_lt hr]
  exact ⟨bill_nonneg _ _,bill_bound ((Nat.zero_le _).trans_lt hr) _⟩

theorem cost_eventually (μ : Occ) :
    ∀ᶠ R : ℕ in atTop, 0 ≤ total (encode R μ) - total μ - 6*(R:ℝ) ∧
      total (encode R μ) - total μ - 6*(R:ℝ) ≤
        (∑ i, (charge μ i:ℝ)^2) / (2*(R:ℝ)) :=
  (eventually_gt_atTop (size μ)).mono (fun _ hr => cost_bound hr)

private theorem ratio_limit (c : ℝ) :
    Tendsto (fun R : ℕ => c / (2*(R:ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

theorem cost_limit (μ : Occ) :
    Tendsto (fun R : ℕ => total (encode R μ) - total μ - 6*(R:ℝ)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ratio_limit (∑ i, (charge μ i:ℝ)^2)) ((cost_eventually μ).mono (fun _ h => h.1))
      ((cost_eventually μ).mono (fun _ h => h.2))

private theorem delta_scaled (x : ℝ) :
    Tendsto (fun R : ℕ => (R:ℝ) * delta R x) atTop (𝓝 (x^2/2)) := by
  have h : Tendsto (fun R : ℕ => delta R x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ratio_limit (x^2)) (Eventually.of_forall (fun R => delta_pos R x))
        ((eventually_gt_atTop 0).mono (fun _ hr => delta_bound hr x))
  have ht := ((tendsto_const_nhds (x := x^2)).sub (h.pow 2)).div_const 2
  rw [show (x^2 - (0:ℝ)^2) / 2 = x^2/2 by ring] at ht
  refine ht.congr fun R => ?_
  linarith only [delta_identity R x]

/-- The sharp leading coefficient is half the squared Euclidean charge. -/
theorem cost_scaled (μ : Occ) :
    Tendsto (fun R : ℕ => (R:ℝ) * (total (encode R μ) - total μ - 6*(R:ℝ)))
      atTop (𝓝 ((∑ i, (charge μ i:ℝ)^2) / 2)) := by
  rw [Finset.sum_div]
  refine (tendsto_finset_sum _ (fun i _ => delta_scaled (charge μ i))).congr' ?_
  filter_upwards [eventually_gt_atTop (size μ)] with R hr
  rw [encode_total_of_lt hr,bill,Finset.mul_sum]
  rfl

#print axioms cost_nonneg
#print axioms cost_bound
#print axioms cost_eventually
#print axioms cost_limit
#print axioms cost_scaled
end ADM.Slice.Tidal.Fock.Reserve
