import SliceTimeTileRows

/-! # Integrating the truncated row recovers the exact observable -/
noncomputable section
namespace ADM.Slice.TimeTile
open Filter Set MeasureTheory Pair
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G V : ℝ → Op E} {a R r t : ℝ}

theorem cut_integrable (g : Regular G V) (hR : 0 < R) (a t : ℝ) :
    Integrable (cut G V a R t) μ := by
  obtain ⟨M,h⟩ := bounds_at g a hR
  exact (integrable_const M).mono' (cut_meas g a R t).aestronglyMeasurable (h.cut_bound t)

theorem increments (g : Regular G V) (hR : 0 < R) (ht : t ∈ Icc a (a+4*R)) :
    (∫ u in Ioc 0 (edge a R t), row G V a R u) = G t - G a := by
  have he := edge_mem hR ht
  have hd (u : ℝ) : HasDerivAt (fun v => G (a+4*R*v)) ((4*R) • V (a+4*R*u)) u := by
    simpa only [Function.comp_def,mul_one] using
      (g.deriv (a+4*R*u)).scomp u (((hasDerivAt_id' u).const_mul (4*R)).const_add a)
  have hc : Continuous (fun u => (4*R) • V (a+4*R*u)) :=
    continuous_const.smul (g.continuous.comp (by fun_prop))
  calc
    _ = ∫ u in Ioc 0 (edge a R t), (4*R) • V (a+4*R*u) := by
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu => if_neg (not_le.mpr hu.1)
    _ = G (a+4*R*edge a R t) - G (a+4*R*0) := by
      rw [← intervalIntegral.integral_of_le he.1]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        (hc.intervalIntegrable _ _)
    _ = _ := by
      rw [edge,mul_div_cancel₀ _ (by positivity : 4*R ≠ 0), add_sub_cancel, mul_zero, add_zero]

theorem cut_integral (g : Regular G V) (hR : 0 < R) (ht : t ∈ Icc a (a+4*R)) :
    (∫ u, cut G V a R t u ∂μ) = G t := by
  obtain ⟨M,h⟩ := bounds_at g a hR
  have hi : IntegrableOn (row G V a R) (Ioc (-1 : ℝ) 1) volume :=
    (integrable_const (μ:=μ) M).mono' (row_meas g a R).aestronglyMeasurable
      (line_mem.mono (h.cap · ·))
  have he := edge_mem hR ht
  have hs : Iic (edge a R t) ∩ Ioc (-1 : ℝ) 1 = Ioc (-1) (edge a R t) := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans he.2⟩⟩
  have hcut : cut G V a R t = (Iic (edge a R t)).indicator (row G V a R) := by
    ext u
    simp only [cut,indicator,mem_Iic]
  have hn : Disjoint (Ioc (-1 : ℝ) 0) (Ioc 0 (edge a R t)) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy.1
  have h₁ : Ioc (-1 : ℝ) 0 ⊆ Ioc (-1 : ℝ) 1 := Ioc_subset_Ioc le_rfl (by norm_num)
  have h₂ : Ioc 0 (edge a R t) ⊆ Ioc (-1 : ℝ) 1 := Ioc_subset_Ioc (by norm_num) he.2
  have hv : (∫ u in Ioc (-1 : ℝ) 0, row G V a R u) = G a := by
    refine (setIntegral_congr_fun (g := fun _ => G a) measurableSet_Ioc
      fun _ hu => if_pos hu.2).trans ?_
    rw [setIntegral_const,Measure.real,Real.volume_Ioc]
    norm_num
  rw [hcut,integral_indicator measurableSet_Iic,μ,Measure.restrict_restrict measurableSet_Iic,
    hs,← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1:ℝ) ≤ 0) he.1,
    setIntegral_union hn measurableSet_Ioc (hi.mono_set h₁) (hi.mono_set h₂),hv,
    increments g hR ht]
  abel

#print axioms cut_integral
end ADM.Slice.TimeTile
