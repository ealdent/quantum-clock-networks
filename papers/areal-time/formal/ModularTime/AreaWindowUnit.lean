import ModularTime.AreaWindowModes

/-! Normalize a solution on each side of the tested mark. The mixed
term with any arc depends only on its endpoint. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1500000
variable {T b c : ℝ} {F f G g S s : ℝ → ℝ}

theorem Solution.scale (h : Solution b S s) (c : ℝ) :
    Solution b (fun t => S t/c) (fun t => s t/c) :=
  ⟨by rw [h.base,zero_div],fun x => (h.df x).div_const c,
    fun x => by rw [← mul_div_assoc]; exact (h.ds x).div_const c⟩

def unit (b T x : ℝ) := wave b x/wave b T
def rate (b T x : ℝ) := speed b x/wave b T

theorem normalized (b T : ℝ) : Solution b (unit b T) (rate b T) :=
  (solves b).scale (wave b T)

theorem at_end (ht : 0 < T) (hb : b < first T) : unit b T T = 1 :=
  div_self (wave_pos ht hb).ne'

theorem optimal (ht : 0 < T) (hb : b < first T) :
    cost T b (unit b T) (rate b T) = edge b T := by
  rw [(normalized _ _).equality ht.le,at_end ht hb,mul_one]
  rfl

theorem Arc.sub (h : Arc T F f) (g₀ : Arc T G g) :
    Arc T (fun x => F x-G x) (fun x => f x-g x) := by
  refine ⟨⟨h.ac.1.sub g₀.ac.1,?_⟩,by rw [h.base,g₀.base,sub_zero],?_⟩
  · intro x hx
    rw [integral_sub (h.ac.sub hx).1 (g₀.ac.sub hx).1,h.ac.2 _ hx,g₀.ac.2 _ hx]
    ring
  apply ((h.energy.add g₀.energy).const_mul (2:ℝ)).mono'
  · exact (h.ac.1.aestronglyMeasurable.sub g₀.ac.1.aestronglyMeasurable).pow 2
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f x-g x)),Pi.add_apply]
  linarith only [sq_nonneg (f x+g x)]

def dot (T : ℝ) (F G : ℝ → ℝ) := ∫ x in Ioc 0 T, F x*G x

theorem dot_comm (T : ℝ) (F G : ℝ → ℝ) : dot T F G = dot T G F := by
  unfold dot
  simp_rw [mul_comm]

theorem cross (h : Arc T F f) (ht : 0 ≤ T) (q : Solution b S s) :
    dot T f s - b*dot T F S = F T*s T := by
  have h₁ := of_derivative (F:=s) (f:=fun x => -b*S x) (T:=T)
    (continuousOn_const.mul q.continuous.1.continuousOn) (fun x _ => q.ds x)
  have h₂ := (h.ac.product ht h₁).2 T (right_mem_Icc.mpr ht)
  have hi := h.ac.1.mul_continuousOn_of_subset q.continuous.2.continuousOn
    measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hj : IntegrableOn (fun x => b*(F x*S x)) (Ioc 0 T) :=
    ((h.ac.continuous ht).mul q.continuous.1.continuousOn).integrableOn_Icc |>.mono_set
      Ioc_subset_Icc_self |>.const_mul _
  simp_rw [show ∀ x, f x*s x+F x*(-b*S x) = f x*s x-b*(F x*S x) from fun x => by ring] at h₂
  rw [integral_sub hi hj,integral_const_mul,h.base,zero_mul,sub_zero] at h₂
  exact h₂

theorem mass_diff (h : IntegrableOn (fun x => F x^2) (Ioc 0 T))
    (j : IntegrableOn (fun x => G x^2) (Ioc 0 T))
    (hi : IntegrableOn (fun x => F x*G x) (Ioc 0 T)) :
    mass T (fun x => F x-G x) = mass T F - 2*dot T F G + mass T G := by
  unfold mass dot
  simp_rw [show ∀ x, (F x-G x)^2 = F x^2-2*(F x*G x)+G x^2 from fun _ => by ring]
  have h' : IntegrableOn (fun x => F x^2-2*(F x*G x)) (Ioc 0 T) := h.sub (hi.const_mul _)
  rw [integral_add h' j,integral_sub h (hi.const_mul _),integral_const_mul]

/-- Error above the minimizer is the quadratic form on an arc with
both endpoints fixed to zero. -/
theorem excess (h : Arc T F f) (ht : 0 < T) (hb : b < first T) (hf : F T = 1) :
    cost T b F f - edge b T =
      cost T b (fun x => F x-unit b T x) (fun x => f x-rate b T x) := by
  have q := normalized b T
  have g := q.arc T
  have hi := h.ac.1.mul_continuousOn_of_subset q.continuous.2.continuousOn
    measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hj := (h.mass_int ht.le)
  have hk := ((h.ac.continuous ht.le).mul q.continuous.1.continuousOn).integrableOn_Icc
    (μ:=volume) |>.mono_set Ioc_subset_Icc_self
  have h₁ := cross h ht.le q
  rw [hf,one_mul,show rate b T T = edge b T from rfl] at h₁
  have h₂ := optimal ht hb
  unfold cost at *
  rw [mass_diff h.energy g.energy hi,mass_diff hj (g.mass_int ht.le) hk]
  linarith only [h₁,h₂]

end ModularTime.Gowdy.Window
