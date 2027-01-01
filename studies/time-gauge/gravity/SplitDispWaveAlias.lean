import SplitDispWaveShift

/-! # Exact arithmetic of the axial mean on all periodic grid sizes -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit TorusSpace Finset SplitADM Repeat Real
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

theorem sin_half_eq_zero (n : ℕ) (k : ℤ) :
    sin (k * mesh n / 2) = 0 ↔ ((n+1 : ℕ) : ℤ) ∣ k := by
  rw [sin_eq_zero_iff,show (k:ℝ) * mesh n / 2 = (k:ℝ) * π / ((n+1:ℕ):ℝ) by
    unfold mesh
    ring]
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨m,hm⟩
    have he : (k:ℝ) = ((n+1:ℕ):ℝ) * m := by
      apply mul_right_cancel₀ Real.pi_pos.ne'
      rw [eq_div_iff hn] at hm
      rw [←hm]
      ring
    exact ⟨m,by exact_mod_cast he⟩
  rintro ⟨m,rfl⟩
  refine ⟨m,?_⟩
  rw [eq_div_iff hn,Int.cast_mul,Int.cast_natCast]
  ring

theorem nonalias_iff (n : ℕ) (k : ℤ) : Nonalias n k ↔ sin (k * mesh n) ≠ 0 := by
  rw [Nonalias,←sin_half_eq_zero,Int.cast_mul,Int.cast_ofNat,
    show (2:ℝ) * k * mesh n / 2 = (k:ℝ) * mesh n by ring]

theorem nonalias_of_band (hk : 0 < (k:ℝ)) (h : |(k:ℝ) * mesh n| < π) : Nonalias n k := by
  rw [nonalias_iff]
  exact (sin_pos_of_pos_of_lt_pi (mul_pos hk (mesh_pos n)) (lt_of_le_of_lt (le_abs_self _) h)).ne'

theorem mean_lap (u : Cell n → ℝ) : mean n (lap u) = 0 := by
  have he (s : Offset) : ∑ x, u (x + rot n s) = ∑ x, u x :=
    Equiv.sum_comp (Equiv.addRight (rot n s)) u
  simp only [mean_eq,lap,←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,he,
    ←Finset.mul_sum]
  ring

theorem mean_cosMode_zero (hk : ¬ (((n+1:ℕ):ℤ) ∣ k)) (δ : ℝ) :
    mean n (cosMode n k δ) = 0 := by
  have h := mean_lap (cosMode n k δ)
  rw [lap_cos,map_smul,smul_eq_mul] at h
  have hs := mt (sin_half_eq_zero n k).mp hk
  have hh := (mesh_pos n).ne'
  exact (mul_eq_zero.mp h).resolve_left (by
    exact neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero (mul_ne_zero (by norm_num) hs) hh)))

theorem mean_const (n : ℕ) (a : ℝ) : mean n (fun _ => a) = a := by
  rw [mean_eq,sum_const,card_univ,nsmul_eq_mul,card_site,inv_mul_cancel_left₀ (count_pos n).ne']

theorem mean_cosMode (n : ℕ) (k : ℤ) (δ : ℝ) :
    mean n (cosMode n k δ) = if ((n+1:ℕ):ℤ) ∣ k then cos δ else 0 := by
  split
  · next h =>
      obtain ⟨m,rfl⟩ := h
      refine Eq.trans (congrArg (mean n) ?_) (mean_const n (cos δ))
      funext x
      have he : ((((n+1:ℕ):ℤ)*m:ℤ):ℝ) * node n x 0 = ((m * lift n x 0:ℤ):ℝ) * (2*π) := by
        rw [node,offset,mesh,Int.cast_mul,Int.cast_natCast,Int.cast_mul]
        have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
        field_simp
      rw [cosMode_apply,he,add_comm,cos_add_int_mul_two_pi]
  · next h => exact mean_cosMode_zero h δ

#print axioms sin_half_eq_zero
#print axioms nonalias_iff
#print axioms nonalias_of_band
#print axioms mean_lap
#print axioms mean_cosMode_zero
#print axioms mean_const
#print axioms mean_cosMode
end ADM.Split.Dispersion
