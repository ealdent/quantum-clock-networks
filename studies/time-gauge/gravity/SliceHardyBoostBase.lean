import SliceHardyGroup

/-! A common frequency shift puts every fixed L² state asymptotically inside
the positive-frequency space. -/
noncomputable section
namespace ADM.Slice.Hardy
open MeasureTheory Set Filter Shift
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000

/-- The part below the moving frequency threshold, in Fourier coordinates. -/
def discarded (n : ℕ) (g : H) : H :=
  ((Lp.memLp g).indicator (measurableSet_Iio (a := -(n : ℝ)))).toLp _

theorem discarded_ae (n : ℕ) (g : H) :
    ⇑(discarded n g) =ᵐ[volume] (Iio (-(n:ℝ))).indicator (⇑g) :=
  MemLp.coeFn_toLp _

theorem discarded_sq (n : ℕ) (g : H) :
    ‖discarded n g‖^2 = (∫ r in Iio (-(n:ℝ)), ⟪g r,g r⟫_ℂ).re := by
  have he : ⟪discarded n g,discarded n g⟫_ℂ = ∫ r in Iio (-(n:ℝ)), ⟪g r,g r⟫_ℂ := by
    rw [L2.inner_def,← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [discarded_ae n g] with r hr
    by_cases h : r < -(n:ℝ) <;> simp [hr,Set.indicator,h]
  rw [← he]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (discarded n g)).symm

theorem discarded_tendsto (g : H) :
    Tendsto (fun n => ‖discarded n g‖) atTop (𝓝 0) := by
  have ha : Antitone (fun n : ℕ => Iio (-(n:ℝ))) :=
    fun _ _ h => Iio_subset_Iio (neg_le_neg (Nat.cast_le.mpr h))
  have he : (⋂ n : ℕ, Iio (-(n:ℝ))) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨n,hn⟩ := exists_nat_gt (-r)
    have h : r < -(n:ℝ) := mem_iInter.mp hr n
    linarith
  have h := tendsto_setIntegral_of_antitone (fun _ => measurableSet_Iio) ha
    ⟨0,(L2.integrable_inner (𝕜 := ℂ) g g).integrableOn⟩
  rw [he,setIntegral_empty] at h
  have hh : Tendsto (fun n => ‖discarded n g‖^2) atTop (𝓝 0) := by
    simp_rw [discarded_sq]
    exact Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh.sqrt

private def trimmed (n : ℕ) (x : H) : H :=
  Gowdy.Weyl.fourier.symm (Gowdy.Weyl.fourier x - discarded n (Gowdy.Weyl.fourier x))

private theorem trimmed_ae (n : ℕ) (x : H) :
    ∀ᵐ r : ℝ ∂volume, r < -(n:ℝ) → Gowdy.Weyl.fourier (trimmed n x) r = 0 := by
  rw [trimmed,LinearIsometryEquiv.apply_symm_apply]
  let g := Gowdy.Weyl.fourier x
  filter_upwards [Lp.coeFn_sub g (discarded n g),discarded_ae n g] with r h hd hr
  change (g - discarded n g) r = 0
  rw [h,Pi.sub_apply,hd,indicator_of_mem (show r ∈ Iio (-(n:ℝ)) from hr),sub_self]

private theorem boost_mem (n : ℕ) (x : H) :
    Gowdy.Weyl.W 0 (n:ℝ) (trimmed n x) ∈ positive := by
  rw [mem_iff,Gowdy.Weyl.fourier_W,neg_zero]
  filter_upwards [Gowdy.Weyl.W_ae (n:ℝ) 0 (Gowdy.Weyl.fourier (trimmed n x)),
    (measurePreserving_sub_right volume (n:ℝ)).quasiMeasurePreserving.ae (trimmed_ae n x)]
    with r hr hz h
  rw [hr,Gowdy.Weyl.action,hz (show r - n < -(n:ℝ) by linarith),mul_zero]

/-- Truncate the frequency tail before boosting. This is the exact
nonnegative-frequency part of the boosted input. -/
def lift (n : ℕ) (x : H) : Space :=
  ⟨Gowdy.Weyl.W 0 (n:ℝ) (trimmed n x),boost_mem n x⟩

theorem lift_error_eq (n : ℕ) (x : H) :
    ‖embed (lift n x) - Gowdy.Weyl.W 0 (n:ℝ) x‖ = ‖discarded n (Gowdy.Weyl.fourier x)‖ := by
  change ‖Gowdy.Weyl.W 0 (n:ℝ) (trimmed n x) - Gowdy.Weyl.W 0 (n:ℝ) x‖ = _
  rw [← map_sub,LinearIsometryEquiv.norm_map,← Gowdy.Weyl.fourier.norm_map (trimmed n x - x),
    map_sub,trimmed,LinearIsometryEquiv.apply_symm_apply,sub_right_comm,sub_self,zero_sub,norm_neg]

theorem lift_error (x : H) :
    Tendsto (fun n : ℕ => ‖embed (lift n x) - Gowdy.Weyl.W 0 (n:ℝ) x‖) atTop (𝓝 0) := by
  simp_rw [lift_error_eq]
  exact discarded_tendsto _

#print axioms discarded_sq
#print axioms discarded_tendsto
#print axioms lift_error_eq
#print axioms lift_error

end ADM.Slice.Hardy
