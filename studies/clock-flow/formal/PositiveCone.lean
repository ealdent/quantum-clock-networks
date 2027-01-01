import ClockFlow.NullAxes

/-! Energy orientation versus algebra inclusion. A single sign test
on the joint spectrum determines the causal future. -/
noncomputable section
namespace ClockFlow.Wedge
variable {u v x y r : ℝ}

/-- Joint spectrum of the two positive generators P, Q.
The second inward translation has generator -Q. -/
structure Shell (S : ℝ → ℝ → Prop) : Prop where
  positive : ∀ p q, S p q → 0 ≤ p ∧ 0 ≤ q
  nonzeroP : ∃ p q, S p q ∧ 0 < p
  nonzeroQ : ∃ p q, S p q ∧ 0 < q
  boost : ∀ r p q, 0 < r → S p q → S (r*p) (q/r)

def Positive (S : ℝ → ℝ → Prop) (u v : ℝ) : Prop :=
  ∀ p q, S p q → 0 ≤ u*p-v*q

namespace Shell
variable {S : ℝ → ℝ → Prop} (d : Shell S)
include d

theorem energyCone : Cone (fun u v => Positive S u (-v)) := by
  constructor
  · intro x y hx hy p q hpq
    obtain ⟨g,f⟩ := d.positive _ _ hpq
    rw [neg_mul,sub_neg_eq_add]
    exact add_nonneg (mul_nonneg hx g) (mul_nonneg hy f)
  · intro x y u v h k p q hpq
    linarith [h p q hpq,k p q hpq]
  · intro r x y hr h p q hpq
    have g := h _ _ (d.boost r _ _ hr hpq)
    convert g using 1
    ring
  · have e : {y | Positive S (-1) (-y)} =
        ⋂ p : ℝ, ⋂ q : ℝ, ⋂ _ : S p q, {y : ℝ | 0 ≤ -1*p- -y*q} := by
      ext y
      simp [Positive]
    rw [e]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  · have e : {x | Positive S x (- -1)} =
        ⋂ p : ℝ, ⋂ q : ℝ, ⋂ _ : S p q, {x : ℝ | 0 ≤ x*p- - -1*q} := by
      ext x
      simp [Positive]
    rw [e]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  · intro h
    obtain ⟨p,q,k,b⟩ := d.nonzeroP
    linarith [h p q k]
  · intro h
    obtain ⟨p,q,k,b⟩ := d.nonzeroQ
    linarith [h p q k]

theorem positive_iff : Positive S u v ↔ 0 ≤ u ∧ v ≤ 0 := by
  simpa using d.energyCone.exact (x := u) (y := -v)

theorem future : Positive S (x+y) (y-x) ↔ |y| ≤ x := by
  rw [d.positive_iff,abs_le]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

end Shell

variable {G L : Type*} [Group G] [PartialOrder L] [MulAction G L] {M : L} {U V : ℝ → G}

theorem right (a : Axes M U V) (p : Flat U V) :
    inside M U V (x+y) (y-x) ↔ |x| ≤ y := by
  rw [(a.cone p).exact,abs_le]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

end ClockFlow.Wedge
