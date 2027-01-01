import KernelControlRecovery
import ADMSplit
import HJJetProbe

/-! # The regular kernel and ordinary derivatives of complex ADM waves -/
noncomputable section
namespace ADM.Quantum.KernelControl
open TorusSpace Wheeler Filter HJ HJ.Oscillation
open scoped Topology
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 850000

def join (r s : ℝ) := (r : ℂ) + Complex.I * s

@[simp] theorem re_join (r s : ℝ) : (join r s).re = r := by simp [join]
@[simp] theorem im_join (r s : ℝ) : (join r s).im = s := by simp [join]

theorem tendsto_join {f g : ℕ → ℝ} {x y : ℝ} :
    Tendsto (fun n => join (f n) (g n)) atTop (𝓝 (join x y)) ↔
    Tendsto f atTop (𝓝 x) ∧ Tendsto g atTop (𝓝 y) := by
  constructor
  · intro h
    constructor
    · simpa only [Function.comp_def,re_join] using Complex.continuous_re.continuousAt.tendsto.comp h
    · simpa only [Function.comp_def,im_join] using Complex.continuous_im.continuousAt.tendsto.comp h
  · rintro ⟨a,b⟩
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp a).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp b).const_mul Complex.I)

theorem equi_join {f g : ℕ → Point × Point → ℝ} {p : Point × Point}
    (h : EquicontinuousAt (fun n a => join (f n a) (g n a)) p) :
    EquicontinuousAt f p ∧ EquicontinuousAt g p := by
  rw [Metric.equicontinuousAt_iff_right] at h
  constructor <;> refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  · filter_upwards [h ε hε] with a ha
    intro n
    refine lt_of_le_of_lt ?_ (ha n)
    rw [Real.dist_eq,dist_eq_norm]
    simpa only [Complex.sub_re,re_join] using
      Complex.abs_re_le_norm (join (f n p) (g n p) - join (f n a) (g n a))
  · filter_upwards [h ε hε] with a ha
    intro n
    refine lt_of_le_of_lt ?_ (ha n)
    rw [Real.dist_eq,dist_eq_norm]
    simpa only [Complex.sub_im,im_join] using
      Complex.abs_im_le_norm (join (f n p) (g n p) - join (f n a) (g n a))

variable (z : Q)

/-- The regular part is defined on the actual complex function space.
Its independence of the presentation is established by regular_wave. -/
def regular (p : Wave) (i j : J) (x : Point × Point) : ℂ :=
  join (region.entry z p.property.choose i j x)
    (region.entry z p.property.choose_spec.choose i j x)

theorem regular_wave (a b : Poly L) (i j : J) :
    regular z (Domain.wave region.calculus.value a b) i j =
      fun x => join (region.entry z a i j x) (region.entry z b i j x) := by
  let p := Domain.wave region.calculus.value a b
  have e := Domain.amp_inj region.calculus.value
    (show Domain.amp region.calculus.value p.property.choose p.property.choose_spec.choose =
      Domain.amp region.calculus.value a b from p.property.choose_spec.choose_spec)
  funext x
  unfold regular Region.entry Region.mixedKernel
  rw [region.row_eq z e.1,region.row_eq z e.2]

theorem wave_apply (a b : Poly L) :
    (Domain.wave region.calculus.value a b).val z =
      join (region.calculus.val z a) (region.calculus.val z b) := rfl

/-- This identifies the tested Hessian with two nested real derivatives
of the full complex amplitude, along the actual configuration curves. -/
theorem second_wave (a b : Poly L) (v w : Fields J) :
    iterated (Domain.wave region.calculus.value a b).val [v,w] z =
      join (Wheeler.pairing (region.calculus.secondMap z a v) w)
        (Wheeler.pairing (region.calculus.secondMap z b v) w) := by
  have e (q : Q) : firstAt (Domain.wave region.calculus.value a b).val w q =
      join (region.calculus.pair (region.calculus.grad q a) w)
        (region.calculus.pair (region.calculus.grad q b) w) :=
    ((region.calculus.first q w a).ofReal_comp.add
      ((region.calculus.first q w b).ofReal_comp.const_mul Complex.I)).deriv
  rw [iterated,iterated,iterated,funext e]
  exact ((region.calculus.second z v w a).ofReal_comp.add
    ((region.calculus.second z v w b).ofReal_comp.const_mul Complex.I)).deriv

/-- Local uniform control in *both* spatial arguments at the diagonal.
No bound or convergence of a diagonal value enters this definition. -/
def ControlledAt (F : ℕ → Wave) : Prop :=
  ∀ i j : J, ∀ x : Point, EquicontinuousAt (fun n => regular z (F n) i j) (x,x)

#print axioms regular_wave
#print axioms second_wave
#print axioms equi_join
end ADM.Quantum.KernelControl
