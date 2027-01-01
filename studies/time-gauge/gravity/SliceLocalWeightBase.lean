import SliceAccuracyProbe

/-! # One-site actions with arbitrary event-dependent weights

The operators are endomorphisms of the common test domain. Only their
evaluations on good surfaces are specified. We assume no continuity,
differentiability, commutativity or normalization of the coefficients.
-/
noncomputable section
namespace ADM.Slice.LocalWeight
open Pair Filter
open Sample.Binary (site inclined probe)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {R : Surface} {h : ℝ} {P : V → ι → Op E}
  {B : V → Op E} {k : Fin 3}

abbrev Dom (F : ι → Frame) (i₀ : ι) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] := ↥(domain (Multi.chart F i₀) site E)

abbrev oneGen (F : ι → Frame) (i₀ : ι) (p : ι → Op E) (h : ℝ) :=
  Multi.gen F i₀ p h (regular_one site) (regular_zero site)

abbrev pulseGen (F : ι → Frame) (i₀ : ι) (p : ι → Op E) (h : ℝ) (k : Fin 3) :=
  Multi.gen F i₀ p h (regular_pulse site (k,false)) (regular_zero site)

/-- Both generators use the same instantaneous weights. The correction
on the pulse is proportional to its value at the marked site. -/
structure Acts (F : ι → Frame) (i₀ : ι) (h : ℝ) (P : V → ι → Op E) (B : V → Op E)
    (k : Fin 3) (K L : Module.End ℂ (Dom F i₀ E)) : Prop where
  unit : ∀ Ψ A, Good (Multi.chart F i₀) site A →
    (K Ψ).val A = (oneGen F i₀ (P (A 0)) h Ψ).val A + B (A 0) (Ψ.val A)
  pulse : ∀ Ψ A, Good (Multi.chart F i₀) site A →
    (L Ψ).val A = (pulseGen F i₀ (P (A 0)) h k Ψ).val A + (2:ℂ) • B (A 0) (Ψ.val A)

variable {K L : Module.End ℂ (Dom F i₀ E)} {Φ Ψ : Dom F i₀ E}

/-- Equal to a constant along the fiber of a single event. -/
def Fixed (Φ : Dom F i₀ E) (R : Surface) : Prop :=
  ∀ A, Good (Multi.chart F i₀) site A → A 0 = R 0 → Φ.val A = Φ.val R

/-- A section constant on the event fiber has zero derivative in every
regular direction that vanishes at the marked site. -/
theorem Fixed.vary_zero (ha : Fixed Φ R) (hg : Good (Multi.chart F i₀) site R)
    {d : Surface} (hd : Regular site V d) (h₀ : d 0 = 0) :
    vary Φ.val R d = 0 := by
  have hline := Plot.line hg.regular hd 0
  have he : (fun r => Φ.val (line R d r)) =ᶠ[𝓝 (0:ℝ)] fun _ => Φ.val R := by
    filter_upwards [hline.eventually_good (f:=Multi.chart F i₀) (by simpa using hg)] with r hr
    exact ha _ hr (by simp [line_apply,h₀])
  rw [vary, he.deriv_eq, deriv_const']

/-- The difference of the pulse and twice the unit normal perturbs
the first jet, but leaves the marked event fixed. -/
theorem Fixed.pulse (ha : Fixed Φ R) (hg : Good (Multi.chart F i₀) site R)
    (p : ι → Op E) (h : ℝ) (k : Fin 3) :
    (pulseGen F i₀ p h k Φ).val R = (2:ℂ) • (oneGen F i₀ p h Φ).val R := by
  simp only [pulseGen, oneGen, Multi.gen_apply, Submodule.coe_sum, Finset.sum_apply,
    Sample.post_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul]
  apply congrArg (p i)
  let d := deform (F i) (Symbol.pulse (k,false)) 0 R
  let e := deform (F i) 1 0 R
  have hd : Regular site V d :=
    (Multi.point F i₀ i (regular_pulse site (k,false)) (regular_zero site)).regular hg
  have he : Regular site V e :=
    (Multi.point F i₀ i (regular_one site) (regular_zero site)).regular hg
  have hc : Regular site V ((1:ℝ) • d + (-2:ℝ) • e) := by
    intro x hx
    filter_upwards [hd x hx,he x hx] with y hy hz
    exact (hy.const_smul (1:ℝ)).add (hz.const_smul (-2:ℝ))
  have h₀ : ((1:ℝ) • d + (-2:ℝ) • e) 0 = 0 := by
    simp [d,e,deform,Symbol.pulse]
  have hv := ha.vary_zero hg hc h₀
  have hf : Test (Multi.chart F i₀) site Φ.val := Φ.property
  rw [hf.linear hg hd he 1 (-2),one_smul,neg_smul,← sub_eq_add_neg,sub_eq_zero] at hv
  change (-Complex.I * (h:ℂ)) •
      delta (Multi.chart F i₀) site (deform (F i) (Symbol.pulse (k,false)) 0) Φ.val R =
    (2:ℂ) • (-Complex.I * (h:ℂ)) • delta (Multi.chart F i₀) site (deform (F i) 1 0) Φ.val R
  rw [delta_at hg,delta_at hg]
  change (-Complex.I * (h:ℂ)) • vary Φ.val R d =
    (2:ℂ) • (-Complex.I * (h:ℂ)) • vary Φ.val R e
  rw [hv, smul_comm]
  simp only [two_smul]

/-- If two sections agree at all good surfaces their frozen unit-lapse
actions agree there too. No equality is needed off the patch. -/
theorem one_congr (hg : Good (Multi.chart F i₀) site R) (p : ι → Op E) (h : ℝ)
    (he : ∀ A, Good (Multi.chart F i₀) site A → Φ.val A = Ψ.val A) :
    (oneGen F i₀ p h Φ).val R = (oneGen F i₀ p h Ψ).val R := by
  simp only [oneGen, Multi.gen_apply, Submodule.coe_sum, Finset.sum_apply, Sample.post_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (p i) ?_
  change (-Complex.I * (h:ℂ)) • delta (Multi.chart F i₀) site (deform (F i) 1 0) Φ.val R =
    (-Complex.I * (h:ℂ)) • delta (Multi.chart F i₀) site (deform (F i) 1 0) Ψ.val R
  rw [delta_at hg,delta_at hg]
  apply congrArg (fun x : E => (-Complex.I * (h:ℂ)) • x)
  have hline := Plot.line hg.regular
    ((Multi.point F i₀ i (regular_one site) (regular_zero site)).regular hg) 0
  apply Filter.EventuallyEq.deriv_eq
  exact (hline.eventually_good (f:=Multi.chart F i₀) (by simpa using hg)).mono
    fun _ hr => he _ hr

#print axioms Fixed.vary_zero
#print axioms Fixed.pulse
#print axioms one_congr
end ADM.Slice.LocalWeight
