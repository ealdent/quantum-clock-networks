import Formal.ClockResidentDisagree

/-! Both statistics come from one measurement of two commuting signs.
The neighbour sign is marginally fair. Its correlation with the first
sign is a separate observable. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Side
open Finset ComplexConjugate StillGround
variable {m : ℕ} [NeZero m]

theorem involutive : Function.Involutive (flipMark (m := m)) :=
  fun w => by simp [flipMark]

theorem symmetry (f g : Point (2*m) → ℂ) :
    Law.inner (f ∘ flipMark) g = Law.inner f (g ∘ flipMark) := by
  let e : Point (2*m) ≃ Point (2*m) := ⟨flipMark,flipMark,involutive,involutive⟩
  rw [Law.inner,← Equiv.sum_comp e (fun w => conj ((f ∘ flipMark) w) * g w)]
  simp only [e,Equiv.coe_fn_mk,Function.comp_apply,involutive _]
  rfl

def channel (b : Bool) (f : Point (2*m) → ℂ) (w : Point (2*m)) : ℂ :=
  (f w + sign b * f (flipMark w)) / 2

theorem projects (b : Bool) (f : Point (2*m) → ℂ) :
    channel b (channel b f) = channel b f := by
  funext w
  simp only [channel,involutive _]
  cases b <;> simp [sign] <;> ring

theorem channels (f : Point (2*m) → ℂ) :
    channel false f + channel true f = f ∧ channel false (channel true f) = 0 := by
  constructor <;> funext w <;> simp [channel,involutive _,sign] <;> ring

theorem split_inner (b : Bool) (f g : Point (2*m) → ℂ) :
    Law.inner f (channel b g) = (Law.inner f g + sign b * Law.inner f (g ∘ flipMark))/2 := by
  simp only [Law.inner,channel,Function.comp_apply,Finset.mul_sum,← Finset.sum_add_distrib,
    div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem left (b : Bool) (f g : Point (2*m) → ℂ) :
    Law.inner (channel b f) g = Law.inner f (channel b g) := by
  rw [split_inner,← symmetry]
  simp only [Law.inner,channel,map_div₀,map_add,map_mul,sign_real,map_ofNat,Function.comp_apply]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem simultaneous (b : Bool) (f : Point (2*m) → ℂ) :
    ports.O (channel b f) = channel b (ports.O f) := by
  funext w
  have h := congrFun (commutes f) w
  simp only [channel,Port.O,Function.comp_apply] at h ⊢
  rw [← h]
  ring

variable {A : RecordRule (2*m)} {f : Point (2*m) → ℂ}

theorem fair (hf : Supported A f) : Law.inner f (f ∘ flipMark) = 0 := by
  apply sum_eq_zero
  rintro ⟨a,u,d⟩ _
  by_cases h : d = A a u
  · subst d
    have e : StillGround.flip (near a) (A a u) ≠ A a u := by
      intro h'
      have t := congrFun h' (near a)
      simp [StillGround.flip] at t
    simp [flipMark,off_mark hf _ _ _ e]
  · rw [off_mark hf _ _ _ h,map_zero,zero_mul]

theorem halves (hf : Supported A f) (b : Bool) :
    Law.mass (channel b f) = Law.mass f / 2 := by
  apply Complex.ofReal_injective
  rw [← Law.norm, left,projects,split_inner,fair hf,Law.norm]
  simp

theorem average (f : Point (2*m) → ℂ) (b : Bool) :
    signal (channel b f) =
      (signal f + (if b then -1 else 1) * signal (f ∘ C))/2 := by
  rw [observed,signal,signal,simultaneous,left,projects,split_inner]
  cases b <;> simp [sign,Complex.div_ofNat_re]

/-- b=false denotes W=+1. The other two entries follow by subtraction
from the marginal mass of each W outcome. -/
theorem table (hf : Supported A f) (b : Bool) :
    Law.mass (ports.plus (channel b f)) =
      (Law.mass f + signal f + (if b then -1 else 1) * signal (f ∘ C))/4 := by
  rw [Port.born,halves hf]
  change (Law.mass f / 2 + signal (channel b f))/2 = _
  rw [average]
  ring

end ClockNetwork.Resident.Ring.Side
