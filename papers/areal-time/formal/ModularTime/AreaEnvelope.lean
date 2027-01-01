import ModularTime.AreaTwoPoint

/-! Simultaneous recovery under an expected loss allowance. The
pairwise tests also construct a single rule for every label. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Set Real
set_option maxHeartbeats 900000
variable {T X : Type*} {v a : T → ℝ} {c : T → X → ℝ} {r E : ℝ}

def radius (c : T → X → ℝ) (E r : ℝ) (a : T → ℝ) (t : T) (x : X) :=
  √(r + a t*(c t x-E))

def widthTest (v : T → ℝ) (c : T → X → ℝ) (E r : ℝ) (a : T → ℝ) : Prop :=
  (∀ t, 0 ≤ a t ∧ a t * E ≤ r) ∧
  ∀ s t x, |v s-v t| ≤ radius c E r a s x + radius c E r a t x

def rule (v : T → ℝ) (c : T → X → ℝ) (E r : ℝ) (a : T → ℝ) (x : X) :=
  sSup (range (fun t => v t - radius c E r a t x))

theorem widthTest.upper (h : widthTest v c E r a) (t : T) (x : X) :
    v t + radius c E r a t x ∈ upperBounds (range (fun s => v s - radius c E r a s x)) := by
  rintro y ⟨s,rfl⟩
  linarith only [(abs_le.mp (h.2 s t x)).2]

theorem widthTest.at_rule (h : widthTest v c E r a) (t : T) (x : X) :
    |rule v c E r a x - v t| ≤ radius c E r a t x := by
  have hs : BddAbove (range (fun s => v s - radius c E r a s x)) := ⟨_,h.upper t x⟩
  have hm : v t - radius c E r a t x ∈ range (fun s => v s - radius c E r a s x) := ⟨t,rfl⟩
  unfold rule
  rw [abs_le]
  exact ⟨by linarith only [le_csSup hs hm],by linarith only [csSup_le ⟨_,hm⟩ (h.upper t x)]⟩

theorem widthTest.bounds (h : widthTest v c E r a) (hc : ∀ t x, 0 ≤ c t x) (t : T) :
    Majorant (c t) (fun x => (rule v c E r a x-v t)^2) E r (a t) := by
  refine ⟨(h.1 t).1,(h.1 t).2,fun x => ?_⟩
  have hh : 0 ≤ r + a t*(c t x-E) := by
    linarith only [(h.1 t).2,mul_nonneg (h.1 t).1 (hc t x)]
  have hu := pow_le_pow_left₀ (abs_nonneg _) (h.at_rule t x) 2
  rwa [sq_abs,radius,Real.sq_sqrt hh] at hu

/-- The experiment with a shared random state has a deterministic
pairwise certificate, even for infinitely many parameters. -/
theorem rule_iff (hc : ∀ t x, 0 ≤ c t x) (hz : ∀ t, ∃ x, c t x = 0) (hE : 0 < E) :
    (∃ g : X → ℝ, ∀ t, Two (c t) (fun x => (g x-v t)^2) E r) ↔
      ∃ a, widthTest v c E r a := by
  constructor
  · rintro ⟨g,hg⟩
    choose a ha using fun t =>
      (two_iff hE (fun x => sq_nonneg (g x-v t)) (hz t)).mp (hg t)
    refine ⟨a,fun t => ⟨(ha t).1,(ha t).2.1⟩,fun s t x => ?_⟩
    have hb (u : T) : |g x-v u| ≤ radius c E r a u x :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact (ha u).2.2 x)
    have hu := hb s
    rw [abs_sub_comm] at hu
    exact (abs_sub_le _ (g x) _).trans (add_le_add hu (hb t))
  · rintro ⟨a,h⟩
    exact ⟨_,fun t => (h.bounds hc t).two⟩

/-- The deterministic ambiguity radius is a lower bound on the
shared-state radius. -/
theorem half_gap (hE : 0 ≤ E) (h : widthTest v c E r a) {s t : T} {x : X}
    (hs : c s x ≤ E) (ht : c t x ≤ E) :
    ((v s-v t)/2)^2 ≤ r := by
  have hu (i : T) (hi : c i x ≤ E) : radius c E r a i x ≤ √r :=
    Real.sqrt_le_sqrt (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (h.1 i).1 (sub_nonpos.mpr hi)))
  have h1 := (h.2 s t x).trans (add_le_add (hu s hs) (hu t ht))
  have hr : 0 ≤ r := le_trans (mul_nonneg (h.1 s).1 hE) (h.1 s).2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs,← two_mul,mul_pow,Real.sq_sqrt hr] at h2
  linarith only [h2]

end ModularTime.Gowdy.Shared
