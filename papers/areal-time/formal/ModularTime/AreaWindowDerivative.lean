import ModularTime.AreaWindowUnit

/-! Differentiate the minimum rather than a trigonometric formula.
The quadratic remainder estimate covers the change of branch at b=0. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1600000

variable {T b t c : ℝ} {F f G g : ℝ → ℝ}

theorem integrate_gap (h : Arc T F f) (j : Arc T G g)
    (ht : 0 < T) (hc : b+t < first T) :
    t*(mass T F-mass T G) -
      (first T-b)*mass T (fun x => F x-G x) ≤ t^2/(first T-(b+t))*mass T G := by
  have hi := h.mass_int ht.le
  have hj := j.mass_int ht.le
  have hk := (h.sub j).mass_int ht.le
  have h' : IntegrableOn (fun x => (F x)^2-(G x)^2) (Ioc 0 T) := hi.sub hj
  unfold mass
  rw [← integral_sub hi hj,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub (h'.const_mul _) (hk.const_mul _)]
  apply integral_mono_ae ((h'.const_mul _).sub (hk.const_mul _)) (hj.const_mul _)
  filter_upwards with x
  simp only [Pi.sub_apply]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hc)]
  linarith only [sq_nonneg ((first T-(b+t))*(F x-G x)-t*G x)]

theorem remainder (ht : 0 < T) (hb : b < first T) (hc : b+t < first T) :
    |edge (b+t) T - edge b T+t*mass T (unit b T)| ≤
        t^2/(first T-(b+t))*mass T (unit b T) := by
  have h := (normalized (b+t) T).arc T
  have j := (normalized b T).arc T
  have h1 := j.edge_bound ht hc
  rw [at_end ht hb,one_pow,mul_one] at h1
  have hm := optimal ht hb
  have hn := optimal ht hc
  have h2 := excess h ht hb (at_end ht hc)
  have h3 := (h.sub j).poincare ht (by rw [at_end ht hc,at_end ht hb,sub_self])
  have h4 := integrate_gap h j ht hc
  unfold cost at h1 hm hn h2
  rw [abs_of_nonpos (by linarith only [h1,hm] :
    edge (b+t) T - edge b T+t*mass T (unit b T) ≤ 0)]
  linarith only [h2,h3,h4,hn]

theorem edge_deriv (ht : 0 < T) (hb : b < first T) :
    HasDerivAt (fun a => edge a T) (-mass T (unit b T)) b := by
  let D := mass T (unit b T)
  have hy : Tendsto (fun t : ℝ => |t|/(first T-(b+t))*D) (𝓝[≠] 0) (𝓝 0) := by
    have he : ContinuousAt (fun t : ℝ => |t|/(first T-(b+t))*D) 0 := by
      have : first T-(b+0) ≠ 0 := (by rw [add_zero]; exact (sub_pos.mpr hb).ne')
      fun_prop (disch := exact this)
    simpa [ContinuousWithinAt] using he.continuousWithinAt (s:={(0:ℝ)}ᶜ)
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hy
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, t < first T-b :=
    (eventually_lt_nhds (sub_pos.mpr hb)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,he] with t hz hc
  have ht' : t ≠ 0 := hz
  have he' := remainder ht hb (show b+t < first T by linarith)
  rw [Real.norm_eq_abs,smul_eq_mul,show t⁻¹*(edge (b+t) T-edge b T)- -mass T (unit b T) =
      (edge (b+t) T-edge b T+t*mass T (unit b T))/t by field_simp; ring,
      abs_div,div_le_iff₀ (abs_pos.mpr ht')]
  apply le_trans he'
  unfold D
  rw [show t^2 = |t|^2 by rw [sq_abs]]
  ring_nf
  exact le_rfl

end ModularTime.Gowdy.Window
