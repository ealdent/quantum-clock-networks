import DustRadial

/-! # From a radial series to all profile directions

A profile change can depend on the configuration after a commutator.
The algebra is therefore tested point by point by a separating family
of linear evaluations. Only the value of the changed direction at
that point enters the argument.
-/
noncomputable section
namespace ADM.DustSeries
open Finset
variable {U ι Q Z : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
variable (A : ℕ → Module.End ℝ U) (B C : ι → ℕ → Module.End ℝ U)
variable (p : ℕ → U) (χ : ι → ℕ → U)

def mix (Y : ℕ → ι) (n : ℕ) : Module.End ℝ U :=
  ∑ s ∈ antidiagonal n, B (Y s.1) s.2

theorem mix_act (Y : ℕ → ι) (n : ℕ) :
    act (mix B Y) p n = ∑ s ∈ antidiagonal n, act (B (Y s.1)) p s.2 := by
  simp only [act, mix, LinearMap.sum_apply]
  exact (triple n (fun i j k => B (Y i) j (p k))).symm

theorem mix_delay (Y : ℕ → ι) (n : ℕ) :
    act (delay (mix B Y)) p n =
      ∑ s ∈ antidiagonal n, delay (act (B (Y s.1)) p) s.2 := by
  rw [delay_act]
  cases n with
  | zero => simp [delay]
  | succ n =>
    rw [delay, mix_act, Finset.Nat.sum_antidiagonal_succ' (f := fun s =>
      delay (act (B (Y s.1)) p) s.2)]
    simp only [delay, zero_add]

def bracket (f : ι) := prod A (B f) - prod (B f) A
def drift (f : ι) := C f - (B f + degree (B f))


variable (e : Q → U →ₗ[ℝ] Z) (Y : Q → ι → ℕ → ι)

/-- The bracket is a reparametrization of the profile with a
configuration-dependent direction. The drift compensates for it. -/
structure Consistent : Prop where
  separate : ∀ v w, (∀ q, e q v = e q w) → v = w
  comm : ∀ q f n k, e q (bracket A B f n (p k)) = -e q (χ (Y q f n) k)
  change : ∀ q f n v, e q (drift B C f n v) =
    e q (delay (delay (mix B (Y q f))) n v)

variable {A B C p χ e Y}
variable (h : Consistent A B C p χ e Y)

include h in
theorem Consistent.cancel (f : ι) (n : ℕ)
    (ih : ∀ i ≤ n, ∀ g, χ g i = delay (act (B g) p) i) :
    act (drift B C f) p n + delay (act (bracket A B f) p) n = 0 := by
  apply h.separate
  intro q
  have he : e q (act (drift B C f) p n) =
      e q (act (delay (delay (mix B (Y q f)))) p n) := by
    simp only [act, map_sum, h.change]
  rw [map_add, map_zero, he, delay_act]
  cases n with
  | zero => simp [delay]
  | succ n =>
    rw [delay, delay, mix_delay, act, map_sum, map_sum, ← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    have h' := mem_antidiagonal.mp hi
    rw [h.comm, ih i.2 (by omega), add_neg_cancel]


include h in
/-- The radial initial value problem solves every lapse equation
coefficientwise. Each step uses lower-order equations only. -/
theorem Consistent.flat (hp : deriv p = act A p) (h₀ : ∀ f, χ f 0 = 0)
    (hc : ∀ f, deriv (χ f) = act (C f) p + act A (χ f)) (n : ℕ) (f : ι) :
    χ f n = delay (act (B f) p) n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => rw [h₀, delay]
    | succ n =>
      have hlow : ∀ i ≤ n, ∀ g, χ g i = delay (act (B g) p) i :=
        fun i hi => ih i (Nat.lt_succ_of_le hi)
      have ha : act A (χ f - delay (act (B f) p)) n = 0 := by
        apply sum_eq_zero
        intro i hi
        have h' := mem_antidiagonal.mp hi
        rw [Pi.sub_apply, hlow i.2 (by omega), sub_self, map_zero]
      have he := congrFun (residual (B := B f) hp (hc f)) n
      rw [Pi.add_apply, Pi.add_apply, ha, zero_add] at he
      have hz := he.trans (h.cancel f n hlow)
      rw [deriv, Pi.sub_apply] at hz
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by positivity))

#print axioms mix_delay
#print axioms Consistent.cancel
#print axioms Consistent.flat
end ADM.DustSeries
