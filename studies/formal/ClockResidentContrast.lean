import Formal.ClockResidentPartner

/-! Sum the detector response over the complete matching. No event at
an endpoint of either arm is removed. The two amplitudes on a given
pair may have arbitrary weights and phases. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset ComplexConjugate
variable {m : ℕ}

abbrev Input (m : ℕ) := Data (2*m)

def amp (A : RecordRule (2*m)) (f : Point (2*m) → ℂ) (e : Edge m) (u : Input m) (t : Bool) :=
  f (row A (endAt e t,u))

def aligned (A : RecordRule (2*m)) (e : Edge m) (u : Input m) :=
  Match A (stripe e.1 (site e.2).val) (site e.2) u

instance alignedDec (A : RecordRule (2*m)) (e : Edge m) (u : Input m) :
    Decidable (aligned A e u) := matchDec _ _ _ _

variable {A : RecordRule (2*m)} {f : Point (2*m) → ℂ}

theorem opposite_end (e : Edge m) (t : Bool) :
    StillGround.flip (site e.2) (endAt e t).val = (endAt e (!t)).val := by
  cases t
  · exact (ends e).symm
  · rw [ends,flip_flip]; rfl

theorem match_end (e : Edge m) (u : Input m) (t : Bool) :
    Match A (endAt e t).val (site e.2) u ↔ aligned A e u := by
  cases t
  · rfl
  · rw [ends,other_end]; rfl

variable [NeZero m]

def TestBlank (A : RecordRule (2*m)) := ∀ k : Fin m, BlankAt A (site k)

omit [NeZero m] in
theorem at_sites (ha : Dark A) : TestBlank A := fun _ a u => ha a u _

theorem across (ha : TestBlank A) (hf : Supported A f) (e : Edge m) (u : Input m) (t : Bool) :
    amp A (ports.O f) e u t =
      if aligned A e u then (q:ℂ) * amp A f e u (!t) else 0 := by
  unfold amp row
  simp only [paired_value hf ports _ _ _ (on_pair e t) (ha e.2),opposite_end,match_end]

theorem sum_pairs {X : Type*} [AddCommMonoid X] (A : RecordRule (2*m)) (g : Point (2*m) → X)
    (h : ∀ z, penalty (frame A z) ≠ 0 → g z = 0) :
    (∑ z, g z) = ∑ e : Edge m, ∑ u : Input m,
      (g (row A (endAt e false,u)) + g (row A (endAt e true,u))) := by
  let r (v : Legal (2*m)) := ∑ u : Input m, g (row A (v,u))
  rw [sum_rows A g h,Fintype.sum_prod_type]
  change ∑ v, r v = _
  rw [← Equiv.sum_comp (matchAll (m := m)) r, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool,sum_add_distrib,add_comm]
  rfl

def weight (A : RecordRule (2*m)) (f : Point (2*m) → ℂ) (e : Edge m) (u : Input m) :=
  Complex.normSq (amp A f e u false) + Complex.normSq (amp A f e u true)

def agreement (A : RecordRule (2*m)) (f : Point (2*m) → ℂ) : ℝ :=
  ∑ e : Edge m, ∑ u : Input m, if aligned A e u then weight A f e u else 0

theorem total (hf : Supported A f) : Law.mass f = ∑ e, ∑ u, weight A f e u :=
  sum_pairs A (fun z => Complex.normSq (f z)) (fun z h => by simp [hf z h])

def signal (f : Point (2*m) → ℂ) := (Law.inner f (ports.O f)).re

def cross (x y : ℂ) := 2 * (conj x * y).re

theorem elementary (x y : ℂ) :
    (conj x * ((q:ℂ) * y)).re + (conj y * ((q:ℂ) * x)).re = q * cross x y := by
  simp [cross,Complex.mul_re,Complex.mul_im]
  ring

theorem measured (ha : TestBlank A) (hf : Supported A f) :
    signal f = q * ∑ e : Edge m, ∑ u : Input m, if aligned A e u then
      cross (amp A f e u false) (amp A f e u true) else 0 := by
  simp only [signal,Law.inner,Complex.re_sum]
  rw [sum_pairs A (fun z => (conj (f z) * ports.O f z).re)
    (fun z h => by simp [hf z h]),mul_sum]
  apply sum_congr rfl
  intro e _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  change (conj (amp A f e u false) * amp A (ports.O f) e u false).re +
    (conj (amp A f e u true) * amp A (ports.O f) e u true).re = _
  rw [across ha hf,across ha hf]
  by_cases h : aligned A e u
  · simp only [h,if_true,Bool.not_true,Bool.not_false]
    exact elementary _ _
  · simp [h]

theorem cross_le (x y : ℂ) : |cross x y| ≤ Complex.normSq x + Complex.normSq y := by
  rw [abs_le]
  simp [cross,Complex.mul_re,Complex.normSq_apply]
  constructor
  · nlinarith [sq_nonneg (x.re + y.re),sq_nonneg (x.im + y.im)]
  · nlinarith [sq_nonneg (x.re - y.re),sq_nonneg (x.im - y.im)]

theorem certified (ha : TestBlank A) (hf : Supported A f) :
    |signal f| ≤ q * agreement A f := by
  rw [measured ha hf,abs_mul,abs_of_pos q_pos,agreement]
  apply mul_le_mul_of_nonneg_left _ q_pos.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  split
  · exact cross_le _ _
  · simp

theorem ceiling (hf : Supported A f) : agreement A f ≤ Law.mass f := by
  rw [total hf,agreement]
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
  split
  · exact le_rfl
  · exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

end ClockNetwork.Resident.Ring
