import ClockFlow.Capacity

/-! How much of the cyclic order is in the static coupling graph?
The rank of the cross block at any proper cut is the number of runs.
We specify the cyclic successor by its one-orbit induction principle. -/
noncomputable section
namespace ClockFlow.Cut
open Module

variable {P : Type*}
  {next : P → P} {c : ℂ} {d : P → ℂ} {W : (P → ℂ) →ₗ[ℂ] (P → ℂ)}
  {A : P → Prop} [DecidablePred A]

def Tour (next : P → P) : Prop :=
  ∀ (p : P → Prop), (∃ i, p i) → (∀ i, p i → p (next i)) → ∀ i, p i

structure Law (next : P → P) (c : ℂ) (d : P → ℂ)
    (W : (P → ℂ) →ₗ[ℂ] (P → ℂ)) : Prop where
  connected : Tour next
  realD : ∀ i, star (d i) = d i
  imag : star c = -c
  moving : c ≠ 0
  adjacent : ∀ X i, X i + d i • W X i + c • W X i =
    X (next i) + d (next i) • W X (next i) - c • W X (next i)

/-- End of a run inside A. -/
abbrev Ends (A : P → Prop) (next : P → P) := {i // A i ∧ ¬A (next i)}

def keep (A : P → Prop) [DecidablePred A] :
    (P → ℂ) →ₗ[ℂ] (P → ℂ) where
  toFun x i := if A i then x i else 0
  map_add' x y := by ext i; by_cases e : A i <;> simp [e]
  map_smul' a x := by ext i; by_cases e : A i <;> simp [e]

def cross (A : P → Prop) [DecidablePred A] (W : (P → ℂ) →ₗ[ℂ] (P → ℂ)) :=
  (keep (fun i => ¬A i)).comp (W.comp (keep A))

def sample (A : P → Prop) (next : P → P) :
    (P → ℂ) →ₗ[ℂ] (Ends A next → ℂ) where
  toFun x i := x (next i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pulses (A : P → Prop) [DecidablePred A] (next : P → P) :
    (Ends A next → ℂ) →ₗ[ℂ] (P → ℂ) where
  toFun x i := if e : A i ∧ ¬ A (next i) then x ⟨i,e⟩ else 0
  map_add' x y := by
    funext i
    by_cases e : A i ∧ ¬A (next i) <;> simp [e]
  map_smul' a x := by
    funext i
    by_cases e : A i ∧ ¬A (next i) <;> simp [e]

theorem maybe_zero (law : Law next c d W) {i : P} {x : P → ℂ}
    (off : x i = 0) (before : x i + d i • W x i - c • W x i = 0) :
    W x i = 0 := (zero_face (law.realD i) law.imag law.moving (Or.inl off) before).2

/-- The first site of each exterior run determines all other exterior loads. -/
theorem forward (law : Law next c d W) (nonempty : ∃ i, A i)
    {x : P → ℂ} (off : ∀ i, ¬A i → x i = 0)
    (blank : ∀ i, A i → ¬A (next i) → W x (next i) = 0) :
    ∀ i, ¬A i → W x i = 0 := by
  apply law.connected (fun i => ¬A i → W x i = 0)
  · obtain ⟨i,hi⟩ := nonempty
    exact ⟨i,fun e => False.elim (e hi)⟩
  intro i before after
  by_cases hi : A i
  · exact blank i hi after
  · apply maybe_zero law (off _ after)
    rw [← law.adjacent x i, off i hi, before hi]
    simp

theorem upper [Fintype P] (law : Law next c d W) (nonempty : ∃ i, A i) :
    finrank ℂ (LinearMap.range (cross A W)) ≤ Fintype.card (Ends A next) := by
  let f := (sample A next).comp (LinearMap.range (cross A W)).subtype
  have good : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨y,x,rfl⟩ hy
    have blank : ∀ i, A i → ¬A (next i) → W (keep A x) (next i) = 0 := by
      intro i h g
      have e := congrFun hy ⟨i,h,g⟩
      change cross A W x (next i) = 0 at e
      simpa [cross, keep, g] using e
    have h := forward law nonempty (x := keep A x)
      (fun i e => by simp [keep,e]) blank
    apply Subtype.ext
    change cross A W x = 0
    funext i
    by_cases e : A i
    · simp [cross, keep, e]
    · change (if ¬ A i then W (keep A x) i else 0) = 0
      rw [if_pos e, h i e]
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective good

/-- A single input pulse on each interior run cannot cancel across the cut. -/
theorem independent (law : Law next c d W) (proper : ∃ i, ¬A i)
    {x : P → ℂ} (off : ∀ i, ¬(A i ∧ ¬ A (next i)) → x i = 0)
    (out : ∀ i, ¬A i → W x i = 0) : ∀ i, x i = 0 := by
  have before : ∀ i, x i + d i • W x i - c • W x i = 0 := by
    apply law.connected
    · obtain ⟨i,hi⟩ := proper
      exact ⟨i,by simp [off i (fun e => hi e.1), out i hi]⟩
    intro i h
    by_cases last : A i ∧ ¬ A (next i)
    · simp [out _ last.2, off _ (fun e => last.2 e.1)]
    · have z := off i last
      rw [← law.adjacent x i, z, maybe_zero law z h]
      simp
  intro i
  by_cases last : A i ∧ ¬ A (next i)
  · have b := before i
    have a := (law.adjacent x i).trans (before (next i))
    have e : (2*c) • W x i = 0 := by
      calc
        _ = (x i + d i • W x i + c • W x i) -
            (x i + d i • W x i - c • W x i) := by module
        _ = 0 := by rw [a,b,sub_self]
    have z := (smul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero law.moving)
    simpa [z] using b
  · exact off i last

theorem lower [Fintype P] (law : Law next c d W) (proper : ∃ i, ¬A i) :
    Fintype.card (Ends A next) ≤ finrank ℂ (LinearMap.range (cross A W)) := by
  let f := (cross A W).rangeRestrict.comp (pulses A next)
  have good : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y := pulses A next x
    have off : ∀ i, ¬(A i ∧ ¬ A (next i)) → y i = 0 := by
      intro i e
      simp [y,pulses,e]
    have same : keep A y = y := by
      funext i
      by_cases e : A i
      · simp [keep,e]
      · simp [keep,e,off i (fun t => e t.1)]
    have out : ∀ i, ¬A i → W y i = 0 := by
      intro i e
      have t := congrFun (congrArg Subtype.val hx) i
      change (if ¬ A i then W (keep A y) i else 0) = 0 at t
      rwa [if_pos e, same] at t
    have z := independent law proper off out
    funext i
    simpa [y,pulses,i.property] using z i.val
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective good

theorem rank_runs [Fintype P] (law : Law next c d W) (nonempty : ∃ i, A i) (proper : ∃ i, ¬A i) :
    finrank ℂ (LinearMap.range (cross A W)) = Fintype.card (Ends A next) :=
  le_antisymm (upper law nonempty) (lower law proper)

end ClockFlow.Cut
