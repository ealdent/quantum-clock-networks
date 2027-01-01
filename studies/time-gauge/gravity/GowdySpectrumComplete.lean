import GowdySpectrumLadder

/-!
# Completeness of the oscillator ladder

For a displaced vacuum the squared Hermite coefficients sum to one by
the exponential series. The Weyl orbit is total, so no spectral sector
is omitted.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Ladder

theorem norm_label (q p : ℝ) : ‖label q p‖^2 = q^2+p^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [label,sq]

theorem coefficient (q p : ℝ) (n : ℕ) :
    ‖⟪basis n,W q p Weyl.vacuum⟫_ℂ‖^2 =
      Real.exp (-((q^2+p^2)/2)) * (((q^2+p^2)/2)^n / n.factorial) := by
  rw [basis_overlap,vacuum_coefficient,norm_mul,norm_mul,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,mul_pow,
    sq_abs,factor_sq,pow_right_comm,norm_label,sq (Real.exp _),←Real.exp_add,
    show -(q^2+p^2)/4 + -(q^2+p^2)/4 = -((q^2+p^2)/2) by ring]
  rw [div_pow,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem coefficients_sum (q p : ℝ) :
    HasSum (fun n => ‖⟪basis n,W q p Weyl.vacuum⟫_ℂ‖^2) 1 := by
  let a := (q^2+p^2)/2
  have h : HasSum (fun n : ℕ => a^n / n.factorial) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ a
  have he := h.mul_left (Real.exp (-a))
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  exact he.congr_fun fun n => coefficient q p n

theorem expansion (x : H) (hx : HasSum (fun n => ‖⟪basis n,x⟫_ℂ‖^2) (‖x‖^2)) :
    HasSum (fun n => ⟪basis n,x⟫_ℂ • basis n) x := by
  let f := fun n => ⟪basis n,x⟫_ℂ
  let y := fun t : Finset ℕ => ∑ n ∈ t, f n • basis n
  have he (t : Finset ℕ) : ‖y t‖^2 = ∑ n ∈ t, ‖f n‖^2 :=
    orthonormal.orthogonalFamily.norm_sum f t
  have hi (t : Finset ℕ) : (⟪y t,x⟫_ℂ).re = ∑ n ∈ t, ‖f n‖^2 := by
    simp only [y,f,sum_inner,inner_smul_left,Complex.conj_mul',Complex.re_sum,
      ← Complex.ofReal_pow,Complex.ofReal_re]
  have hh : Tendsto (fun t : Finset ℕ => ‖y t - x‖^2) atTop (𝓝 0) := by
    change Tendsto (fun t : Finset ℕ => ∑ n ∈ t, ‖f n‖^2) atTop (𝓝 (‖x‖^2)) at hx
    have h := (tendsto_const_nhds (x := ‖x‖^2)).sub hx
    rw [sub_self] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_sub_sq (𝕜 := ℂ),he]
    change _ = _ - 2 * (⟪y t,x⟫_ℂ).re + _
    rw [hi]
    ring
  change Tendsto y atTop (𝓝 x)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hh.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with t ht
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ht

theorem total : Weyl.Total basis := by
  let K := (Submodule.span ℂ (Set.range basis)).topologicalClosure
  apply eq_top_iff.mpr
  intro x _
  refine vacuum_total.induction (fun y => y ∈ K) (Submodule.isClosed_topologicalClosure _)
    K.zero_mem (fun _ _ => K.add_mem) (fun c _ => K.smul_mem c) ?_ x
  rintro ⟨q,p⟩
  have h : ‖W q p Weyl.vacuum‖^2 = 1 := by
    rw [LinearIsometryEquiv.norm_map,vacuum_norm,one_pow]
  have hsum := expansion (W q p Weyl.vacuum) (by rw [h]; exact coefficients_sum q p)
  have hc : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  exact hc.mem_of_tendsto hsum
    (Eventually.of_forall (fun t => K.sum_mem (fun n _ => K.smul_mem _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,rfl⟩)))))

def axis (j : ℕ × ℕ) := ket₂ (basis j.1) (basis j.2)

theorem axis_orthonormal : Orthonormal ℂ axis := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [axis,inner_ket₂,orthonormal_iff_ite.mp orthonormal,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem axis_total : Total₂ axis := by
  rw [total₂_iff]
  let K := (Submodule.span ℂ (Set.range axis)).topologicalClosure
  have hc : IsClosed (K : Set H₂) := Submodule.isClosed_topologicalClosure _
  apply eq_top_iff.mpr
  intro v _
  refine ket₂_total.induction (fun y => y ∈ K) hc K.zero_mem
    (fun _ _ => K.add_mem) (fun c _ => K.smul_mem c) ?_ v
  rintro ⟨x,y⟩
  refine total.induction (fun z => slot₁ y z ∈ K) (hc.preimage (slot₁ y).continuous)
    (by simpa only [map_zero] using K.zero_mem)
    (fun a b ha hb => by simp only [map_add]; exact K.add_mem ha hb)
    (fun c a ha => by simp only [map_smul]; exact K.smul_mem _ ha) ?_ x
  intro n
  refine total.induction (fun z => slot₂ (basis n) z ∈ K)
    (hc.preimage (slot₂ (basis n)).continuous) (by simpa only [map_zero] using K.zero_mem)
    (fun a b ha hb => by simp only [map_add]; exact K.add_mem ha hb)
    (fun c a ha => by simp only [map_smul]; exact K.smul_mem _ ha) ?_ y
  intro m
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(n,m),rfl⟩)

#print axioms coefficients_sum
#print axioms total
#print axioms axis_orthonormal
#print axioms axis_total
end Ladder
end ADM.Gowdy.Operator.Spectrum
