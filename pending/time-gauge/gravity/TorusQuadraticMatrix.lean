import TorusQuadraticMatrixCoords

/-! # Spectator-independent contractivity of finite block encoding -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Encoding
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (neutral End AllMode AllOcc Space momentum ket)
open AntiWick.Infinite.Occupation (fock_mass)
open Letters (Rest rest inside_add outside_add)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Finset Site} {μ : ι → AllOcc}

/-- Compression to any orthonormal family, without requiring a basis of E. -/
theorem row_bound {e : ι → E} (he : Orthonormal ℂ e) (B : E →L[ℂ] E) (v : ι → ℂ) :
    ∑ i, ‖∑ j, ⟪e i,B (e j)⟫_ℂ * v j‖^2 ≤ ‖B‖^2 * ∑ j, ‖v j‖^2 := by
  let z := ∑ i, v i • e i
  have hz : ‖z‖^2 = ∑ i, ‖v i‖^2 :=
    he.orthogonalFamily.norm_sum v Finset.univ
  have hv (i : ι) : ∑ j, ⟪e i,B (e j)⟫_ℂ * v j = ⟪e i,B z⟫_ℂ := by
    simp only [z,map_sum,map_smul,inner_sum,inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [hv]
  refine (he.sum_inner_products_le (B z)).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm z) 2).trans_eq (by rw [mul_pow,hz])

private def join (A : Finset Site) (μ : ι → AllOcc) (p : Rest A × ι) : AllOcc :=
  μ p.2 + p.1.val

omit [Fintype ι] in
private theorem join_injective (ha : ∀ i, Inside A (μ i)) (hi : Function.Injective μ) :
    Function.Injective (join A μ) := by
  rintro ⟨r,i⟩ ⟨r',i'⟩ h
  change μ i + r.val = μ i' + r'.val at h
  have hh := congrArg (insideOcc A) h
  rw [inside_add (ha i),inside_add (ha i')] at hh
  have he := hi hh
  subst i'
  exact Prod.ext (Subtype.ext (add_left_cancel h)) rfl

private theorem decompose_norm (ha : ∀ i, Inside A (μ i)) (hi : Function.Injective μ)
    (x : Space) :
    ∃ r : ℝ, HasSum (fun ξ : Rest A => ∑ i, ‖x (μ i + ξ.val)‖^2) r ∧ r ≤ ‖x‖^2 := by
  let f : AllOcc → ℝ := fun κ => ‖x κ‖^2
  let g : Rest A × ι → ℝ := f ∘ join A μ
  have hj := join_injective ha hi
  have h : HasSum f (‖x‖^2) := fock_mass x
  have hs : Summable g := h.summable.comp_injective hj
  have hb : ∑' p, g p ≤ ∑' κ, f κ :=
    Summable.tsum_le_tsum_of_inj (join A μ) hj (fun _ _ => sq_nonneg _)
      (fun _ => le_rfl) hs h.summable
  refine ⟨∑' p, g p,?_,hb.trans_eq h.tsum_eq⟩
  exact hs.hasSum.prod_fiberwise (fun r => hasSum_fintype (fun i => g (r,i)))

variable [CompleteSpace E] (ha : ∀ i, Inside A (μ i)) (hm : ∀ i, momentum (μ i) = 0)
  (hi : Function.Injective μ) {e : ι → E} (he : Orthonormal ℂ e) (B : E →L[ℂ] E)

include hi in
theorem output_mass (x : ↥neutral) :
    HasSum (fun ξ : Rest A => ∑ i, ‖((encode ha hm e B).val x).val (μ i + ξ.val)‖^2)
      (‖(encode ha hm e B).val x‖^2) := by
  let y := (encode ha hm e B).val x
  have hz (κ : AllOcc) (hκ : κ ∉ range (join A μ)) : ‖y.val κ‖^2 = 0 := by
    have h : insideOcc A κ ∉ range μ := by
      rintro ⟨i,h⟩
      apply hκ
      exact ⟨(rest A κ,i),by
        change μ i + outsideOcc A κ = κ
        rw [h,occ_decompose]⟩
    rw [show y.val κ = 0 from encode_outside ha hm e B x κ h,norm_zero,zero_pow (by decide)]
  have hs := ((join_injective ha hi).hasSum_iff (f:=fun κ => ‖y.val κ‖^2) hz).mpr
    (fock_mass y.val)
  exact hs.prod_fiberwise (fun _ => hasSum_fintype _)

include hi he in
/-- Spectator quanta are arbitrary. No product-state condition or cutoff on
the total occupation enters the bound. -/
theorem encode_norm : ‖(encode ha hm e B).val‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  obtain ⟨r,hr,hbound⟩ := decompose_norm ha hi x.val
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound (sq_nonneg ‖B‖))
  refine hasSum_le (fun ξ => ?_) (output_mass ha hm hi (e:=e) B x) (hr.mul_left (‖B‖^2))
  simp only [encode_row ha hm hi e B]
  exact row_bound he B (fun j => x.val (μ j + ξ.val))

#print axioms row_bound
#print axioms output_mass
#print axioms encode_norm

end ADM.Quantum.Osgood.Quadratic.Encoding
