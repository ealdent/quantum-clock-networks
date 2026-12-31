import ModularTime.AreaBlend

/-! The second component of the two-frequency statistic removes the
unknown term proportional to 1/j. Its exact response extends smoothly through
zero reciprocal frequency. -/
noncomputable section
namespace ModularTime.Gowdy.Dilation
open Real Set Filter Finset
open scoped Topology
set_option maxHeartbeats 1300000
set_option maxRecDepth 2000

abbrev Chart := ℝ × ℝ
def box (l H a b : ℝ) := Icc l H ×ˢ Icc a b

def principal (κ : ℝ) (x : Chart) := cubic κ x.1 x.2 + 9/25*x.2^3
def triangleMap (κ : ℝ) (x : Chart) := (x.2,principal κ x)
def reading (κ : ℝ) (x : ℝ × Chart) : Chart :=
  (amp κ x.2.1 x.2.2 (x.1/2),
   (4*twist κ x.2.1 x.2.2 x.1 - twist κ x.2.1 x.2.2 (x.1/2))/3)

theorem reading_zero (κ : ℝ) (x : Chart) : reading κ (0,x) = triangleMap κ x := by
  simp [reading,triangleMap,principal,amp,coeff,twist,skew,cubic,rate]
  ring

theorem reading_at (κ v A : ℝ) {u : ℝ} (hu : 0 < u) :
    let f := fun h => (25/6)*(curve κ v A h-1/2)/h
    reading κ (u,v,A) = (f (u/2), 4/(3*u^2)*(f (u/2)-f u)) := by
  intro f
  have he (h : ℝ) (h₀ : 0 < h) : f h = amp κ v A h := by
    unfold f
    rw [(read _ _ _ _).1]
    field_simp
    ring
  rw [he _ (by positivity),he _ hu]
  unfold reading
  dsimp only
  congr 1
  rw [(read _ _ _ (u/2)).2,(read _ _ _ u).2]
  field_simp
  ring

theorem reading_smooth (κ : ℝ) : ContDiff ℝ 1 (reading κ) := by
  have rateCD : ContDiff ℝ 1 (fun z : ℝ × Chart => rate z.2.1 z.1) := by
    unfold rate
    apply ContDiff.sqrt (by fun_prop)
    intro z
    positivity
  have coeffCD : ContDiff ℝ 1 (fun z : ℝ × Chart => coeff κ z.2.1 z.2.2 z.1) := by
    unfold coeff
    fun_prop (disch:=intro z; have := rate_pos z.2.1 z.1; positivity)
  have skewCD : ContDiff ℝ 1 (fun z : ℝ × Chart => skew κ z.2.1 z.2.2 z.1) := by
    unfold skew
    fun_prop (disch:=intro z; have := rate_pos z.2.1 z.1; positivity)
  have ampCD : ContDiff ℝ 1 (fun z : ℝ × Chart => amp κ z.2.1 z.2.2 z.1) := by
    unfold amp
    fun_prop (disch:=intro z; positivity)
  have twistCD : ContDiff ℝ 1 (fun z : ℝ × Chart => twist κ z.2.1 z.2.2 z.1) := by
    unfold twist
    fun_prop (disch:=intro z; positivity)
  have half : ContDiff ℝ 1 (fun z : ℝ × Chart => (z.1/2,z.2)) := by fun_prop
  exact (ampCD.comp half).prodMk (((contDiff_const.mul twistCD).sub
    (twistCD.comp half)).div_const 3)

variable {v w A B l H a b κ : ℝ}
def speed (κ l a : ℝ) := (2*a*l + 3*κ*l^2)/8
def slopeCap (H b : ℝ) := H^2/8+27/25*b^2

theorem triangular (hl : 0 < l) (ha : 0 ≤ a) (hk : 0 ≤ κ)
    (hv : v ∈ Icc l H) (hw : w ∈ Icc l H) (hA : A ∈ Icc a b) (hB : B ∈ Icc a b) :
    speed κ l a * |v-w| ≤ |principal κ (v,A)-principal κ (w,B)| + slopeCap H b * |A-B| := by
  let m := (A*(v+w)+κ*(v^2+v*w+w^2))/8
  let d := w^2/8+9/25*(A^2+A*B+B^2)
  have v0 := hl.le.trans hv.1
  have w0 := hl.le.trans hw.1
  have A0 := ha.trans hA.1
  have B0 := ha.trans hB.1
  have m0 : 0 ≤ m := by unfold m; positivity
  have d0 : 0 ≤ d := by unfold d; positivity
  have hm : speed κ l a ≤ m := by
    unfold m speed
    rw [show 2*a*l = a*(l+l) by ring,show 3*κ*l^2 = κ*(l^2+l*l+l^2) by ring]
    have := hv.1
    have := hw.1
    have := hA.1
    gcongr
  have hd : d ≤ slopeCap H b := by
    unfold d slopeCap
    rw [show 27/25*b^2 = 9/25*(b^2+b*b+b^2) by ring]
    have hb0 := B0.trans hB.2
    have := hw.2
    have := hA.2
    have := hB.2
    gcongr
  have eq : m*(v-w) = principal κ (v,A)-principal κ (w,B)-d*(A-B) := by
    unfold principal cubic m d
    dsimp only
    ring
  calc
    _ ≤ m*|v-w| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ = |m*(v-w)| := by rw [abs_mul,abs_of_nonneg m0]
    _ ≤ _ := by
      rw [eq]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg d0]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) _

theorem chart_inverse (hl : 0 < l) (ha : 0 ≤ a) (hk : 0 ≤ κ) (hm : 0 < speed κ l a)
    (x : Chart) (hx : x ∈ box l H a b) (y : Chart) (hy : y ∈ box l H a b) :
    ‖x-y‖ ≤ (1+(1+slopeCap H b)/speed κ l a)*‖reading κ (0,x)-reading κ (0,y)‖ := by
  obtain ⟨v,A⟩ := x
  obtain ⟨w,B⟩ := y
  have ht := triangular hl ha hk hx.1 hy.1 hx.2 hy.2
  rw [reading_zero,reading_zero]
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,triangleMap,Real.norm_eq_abs]
  let D := max |A-B| |principal κ (v,A)-principal κ (w,B)|
  have hd : |A-B| ≤ D := le_max_left _ _
  have hd' : |principal κ (v,A)-principal κ (w,B)| ≤ D := le_max_right _ _
  have h0 : 0 ≤ slopeCap H b := by unfold slopeCap; positivity
  have h1 : 0 ≤ D := (abs_nonneg _).trans hd
  have hv : |v-w| ≤ (1+slopeCap H b)/speed κ l a*D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    linarith only [ht,hd',mul_le_mul_of_nonneg_left hd h0]
  rw [add_mul,one_mul]
  exact max_le (hv.trans (le_add_of_nonneg_left h1)) (hd.trans
    (le_add_of_nonneg_right (by change 0 ≤ _ * D; positivity)))

theorem block_inverse (hl : 0 < l) (ha : 0 ≤ a) (hk : 0 ≤ κ) (hm : 0 < speed κ l a)
    (H b : ℝ) :
    ∃ δ > 0, ∀ (ι : Type*) [Fintype ι], ∀ u w : ι → ℝ, (∀ j, u j ∈ Ico (0:ℝ) δ) →
      (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 → ∀ x ∈ box l H a b, ∀ y ∈ box l H a b,
      ‖x-y‖ ≤ 2*(1+(1+slopeCap H b)/speed κ l a) *
        ‖blend (reading κ) u w x - blend (reading κ) u w y‖ :=
  stable (reading_smooth κ) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (by unfold slopeCap; positivity)
    (chart_inverse hl ha hk hm)

end ModularTime.Gowdy.Dilation
