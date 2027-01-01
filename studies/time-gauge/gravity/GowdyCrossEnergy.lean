import GowdyCrossEnergyIdentity

/-! # Sharp energy bounds for the nonlinear Gowdy characteristic system

The maximum of the two null energies cannot increase to the future.
To the past the analogous bound uses the energies multiplied by t².
The cone estimates use initial values only on the causal interval.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Real Set
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {u : Bundle} {l r s t x B : ℝ}

private theorem in_strip (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    cone s t x ⊆ Icc l r ×ˢ (univ : Set ℝ) :=
  fun _ hp => ⟨uIcc_subset_Icc hs ht hp.1,mem_univ _⟩

theorem Solves.forward_cone (hu : Solves u l r) (hl : 0 < l)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hst : s ≤ t)
    (h : ∀ a y, |y-x| ≤ |s-t| → energy u a s y ≤ B) (a : Bool) :
    energy u a t x ≤ B := by
  refine cone_bound (F := fun i p => energy u i p.1 p.2)
    (fun i => (hu.energy_cont i).mono (in_strip hs ht)) ?_ h a
  intro i p hp hm
  have hv := uIcc_subset_Icc hs ht hp.1
  have hv' := hl.trans_le hv.1
  have h₁ : 0 ≤ energy u i p.1 p.2 + coupling u p.1 p.2 :=
    by linarith [(abs_le.mp (coupling_le hm)).1]
  exact ⟨_,mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₁) hv'.le) (sub_nonneg.mpr hst),
    (hu.energy_rate hv i p.2).mono (uIcc_subset_Icc hs ht)⟩

theorem Solves.backward_cone (hu : Solves u l r) (hl : 0 < l)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hts : t ≤ s)
    (h : ∀ a y, |y-x| ≤ |s-t| → energy u a s y ≤ B) (a : Bool) :
    t^2 * energy u a t x ≤ s^2 * B := by
  refine cone_bound (F := fun i p => p.1^2 * energy u i p.1 p.2)
    (fun i => (continuous_fst.pow 2).continuousOn.mul
      ((hu.energy_cont i).mono (in_strip hs ht))) ?_
    (fun b y hy => mul_le_mul_of_nonneg_left (h b y hy) (sq_nonneg s)) a
  intro i p hp hm
  have hv := uIcc_subset_Icc hs ht hp.1
  have hv' := hl.trans_le hv.1
  have h₁ : energy u (!i) p.1 p.2 ≤ energy u i p.1 p.2 :=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hv')).mp hm
  exact ⟨_,mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hv'.le (sub_nonneg.mpr (abs_le.mp (coupling_le h₁)).2)) (sub_nonpos.mpr hts),
    (hu.weighted_rate hl hv i p.2).mono (uIcc_subset_Icc hs ht)⟩

theorem Solves.energy_forward (hu : Solves u l r) (hl : 0 < l)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hst : s ≤ t)
    (h : ∀ a y, energy u a s y ≤ B) (a : Bool) (x : ℝ) :
    energy u a t x ≤ B :=
  hu.forward_cone hl hs ht hst (fun b y _ => h b y) a

theorem Solves.energy_backward (hu : Solves u l r) (hl : 0 < l)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hts : t ≤ s)
    (h : ∀ a y, energy u a s y ≤ B) (a : Bool) (x : ℝ) :
    t^2 * energy u a t x ≤ s^2 * B :=
  hu.backward_cone hl hs ht hts (fun b y _ => h b y) a

theorem Solves.local_bound (hu : Solves u l r) (hl : 0 < l)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (h : ∀ i y, |y-x| ≤ |s-t| → |u i (s,y)| ≤ B) (i : Face) :
    |u i (t,x)| ≤ √2 * (s / min s t) * B := by
  have hB := (abs_nonneg (u i (s,x))).trans (h i x (by simp))
  have ha (a : Bool) (y : ℝ) (hy : |y-x| ≤ |s-t|) : energy u a s y ≤ 2*B^2 := by
    have hb (j : Face) : u j (s,y)^2 ≤ B^2 :=
      (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h j y hy) 2)
    rw [energy,two_mul]
    exact add_le_add (hb _) (hb _)
  have hs' := hl.trans_le hs.1
  have ht' := hl.trans_le ht.1
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine (component_le u i t x).trans ?_
  rcases le_total s t with hst | hst
  · rw [min_eq_left hst,div_self hs'.ne',one_pow,mul_one]
    exact hu.forward_cone hl hs ht hst ha i.1
  rw [min_eq_right hst,div_pow]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht')).mp
  exact (hu.backward_cone hl hs ht hst ha i.1).trans_eq (by field_simp)

theorem Solves.bound (hu : Solves u l r) (hl : 0 < l) (hs : s ∈ Icc l r)
    (hB : 0 ≤ B) (h : ∀ i x, |u i (s,x)| ≤ B) (i : Face) (t x : ℝ) (ht : t ∈ Icc l r) :
    |u i (t,x)| ≤ 2 * (s/l) * B := by
  have hs' := hl.trans_le hs.1
  have ht' := hl.trans_le ht.1
  have h₂ : √(2:ℝ) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  refine (hu.local_bound (x := x) hl hs ht (fun j y _ => h j y) i).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h₂ (div_le_div_of_nonneg_left hs'.le hl (le_min hs.1 ht.1))
      (by positivity) (by norm_num)) hB

#print axioms Solves.forward_cone
#print axioms Solves.backward_cone
#print axioms Solves.energy_forward
#print axioms Solves.energy_backward
#print axioms Solves.local_bound
#print axioms Solves.bound
end ADM.Gowdy.Cross.Char
