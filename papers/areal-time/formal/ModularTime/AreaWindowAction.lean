import ModularTime.AreaWindowPrimitive

/-! Sharp endpoint energy with a spectral shift. The competing path
only needs an integrable velocity with finite integrated square.
A shift of the comparison solution regularizes the endpoint. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1450000

variable {T b : ℝ} {F f S s : ℝ → ℝ}

def mass (T : ℝ) (F : ℝ → ℝ) := ∫ x in Ioc 0 T, (F x)^2

def cost (T b : ℝ) (F f : ℝ → ℝ) := mass T f - b*mass T F

structure Arc (T : ℝ) (F f : ℝ → ℝ) : Prop where
  ac : Primitive T F f
  base : F 0 = 0
  energy : IntegrableOn (fun x => (f x)^2) (Ioc 0 T)

structure Solution (b : ℝ) (S s : ℝ → ℝ) : Prop where
  base : S 0 = 0
  df : ∀ x, HasDerivAt S (s x) x
  ds : ∀ x, HasDerivAt s (-b*S x) x

theorem Arc.mass_int (h : Arc T F f) (ht : 0 ≤ T) :
    IntegrableOn (fun x => F x^2) (Ioc 0 T) :=
  ((h.ac.continuous ht).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem Arc.riccati (h : Arc T F f) (ht : 0 ≤ T) {r : ℝ → ℝ}
    (hr : ∀ x ∈ Icc 0 T, HasDerivAt r (-b - (r x)^2) x) :
    r T * (F T)^2 ≤ cost T b F f := by
  have hc : ContinuousOn r (Icc 0 T) :=
    continuousOn_of_forall_continuousAt (fun x hx => (hr x hx).continuousAt)
  have h1 := of_derivative (f:=fun x => -b-(r x)^2) (continuousOn_const.sub (hc.pow 2)) hr
  have h2 := h1.product ht (h.ac.square ht)
  have he := h2.2 _ (right_mem_Icc.mpr ht)
  dsimp only at he
  rw [h.base,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at he
  have h3 : IntegrableOn (fun x => b*F x^2) (Ioc 0 T) := (h.mass_int ht).const_mul _
  unfold cost mass
  rw [← he,← integral_const_mul,← integral_sub h.energy h3]
  apply integral_mono_ae h2.1 (h.energy.sub h3)
  filter_upwards with x
  simp only [Pi.sub_apply]
  linarith only [sq_nonneg (f x-r x*F x)]

theorem Solution.continuous (h : Solution b S s) : Continuous S ∧ Continuous s :=
  ⟨continuous_iff_continuousAt.mpr (fun x => (h.df x).continuousAt),
    continuous_iff_continuousAt.mpr (fun x => (h.ds x).continuousAt)⟩

theorem Solution.arc (h : Solution b S s) (T : ℝ) : Arc T S s :=
  ⟨of_derivative h.continuous.2.continuousOn (fun x _ => h.df x),h.base,
    (h.continuous.2.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self⟩

theorem Solution.equality (h : Solution b S s) (ht : 0 ≤ T) :
    cost T b S s = s T*S T := by
  have h1 := of_derivative (F:=s) (f:=fun x => -b*S x) (T:=T)
    (continuousOn_const.mul h.continuous.1.continuousOn) (fun x _ => h.ds x)
  have h2 := ((h.arc T).ac.product ht h1).2 T (right_mem_Icc.mpr ht)
  have hi : IntegrableOn (fun x => b*S x^2) (Ioc 0 T) := ((h.arc T).mass_int ht).const_mul _
  simp_rw [show ∀ x, s x*s x+S x*(-b*S x) = (s x)^2-b*(S x)^2 from fun _ => by ring] at h2
  rw [h.base,zero_mul,sub_zero,integral_sub (h.arc T).energy hi,integral_const_mul,mul_comm (S T)] at h2
  exact h2

theorem Solution.regular (h : Solution b S s) (x a : ℝ) (hp : 0 < S (x+a)) :
    HasDerivAt (fun t => s (t+a)/S (t+a)) (-b-(s (x+a)/S (x+a))^2) x := by
  have hl := (hasDerivAt_id' x).add_const a
  have hf := (h.df (x+a)).comp x hl
  have hg := (h.ds (x+a)).comp x hl
  convert hg.div hf hp.ne' using 1
  simp only [Function.comp_apply,mul_one]
  field_simp

theorem Arc.endpoint (h : Arc T F f) (ht : 0 < T) (w : Solution b S s)
    {L : ℝ} (hL : T < L) (hp : ∀ y ∈ Ioo 0 L, 0 < S y) :
    s T/S T * (F T)^2 ≤ cost T b F f := by
  have hx : ContinuousAt (fun a => s (T+a)/S (T+a) * (F T)^2) 0 := by
    apply ContinuousAt.mul _ continuousAt_const
    apply ContinuousAt.div
    · exact (w.continuous.2.comp (continuous_const.add continuous_id')).continuousAt
    · exact (w.continuous.1.comp (continuous_const.add continuous_id')).continuousAt
    simpa only [add_zero] using (hp T ⟨ht,hL⟩).ne'
  have hlim : Tendsto (fun a => s (T+a)/S (T+a) * (F T)^2) (𝓝[>] (0:ℝ))
      (𝓝 (s T/S T * (F T)^2)) := by
    simpa only [ContinuousWithinAt,add_zero] using hx.continuousWithinAt (s:=Ioi 0)
  apply le_of_tendsto hlim
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, a < L-T :=
    (eventually_lt_nhds (sub_pos.mpr hL)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,ha] with a ha₀ ha₁
  have ha' : 0 < a := ha₀
  exact h.riccati ht.le (r:=fun x => s (x+a)/S (x+a))
    (fun x hx' => w.regular x a (hp (x+a) ⟨add_pos_of_nonneg_of_pos hx'.1 ha',
      by linarith only [ha₁,hx'.2]⟩))

end ModularTime.Gowdy.Window
