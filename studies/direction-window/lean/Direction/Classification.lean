import Direction.Shell

-- ClockLastWindowDelay.lean

/-!
A prefix ending just before the universal cutoff can hide a genuine direction only if all positive lags below the penultimate dimension vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

def Gap (f : ℕ → X → ℂ) (t : ℕ) := ∀ i, 0 < i → i < t → lag f i = 0

def Delayed (f g : ℕ → X → ℂ) (t : ℕ) := ¬Window f g (2*t) ∧ Window f g (2*t+1)

def Witness (f : ℕ → X → ℂ) (t : ℕ) := Gap f t ∧ (triangle f t t).im ≠ 0

theorem restrict (u : Orbit f) (v : Orbit g) (h : ¬Window f g m) (a : k ≤ m) :
    ¬Window f g k := by
  obtain ⟨c,w,q⟩ := (phase_match u v).mp h
  exact (phase_match u v).mpr ⟨c,w,fun i r j s => q i (r.trans_le a) j (s.trans_le a)⟩

theorem later (u : Orbit f) (v : Orbit g) (h : Window f g m) (a : m ≤ k) :
    Window f g k := by
  by_contra q
  exact restrict u v q a h

theorem cutoff (u : Orbit f) (v : Orbit g) :
    Delayed f g t ↔ ∀ m, Window f g m ↔ 2*t+1 ≤ m := by
  constructor
  · intro h m
    exact ⟨fun r => Nat.le_of_not_gt fun j => restrict u v h.1 (by omega) r,later u v h.2⟩
  intro p
  exact ⟨fun r => by have := (p _).mp r; omega,(p _).mpr le_rfl⟩

theorem required (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ t+1)
    (h : Delayed f g t) : Gap f t := by
  intro i a w
  by_contra e
  have s := (SignWindow.active u v b a (by omega) e).mpr (fun r => adverse r _ h.2)
  exact restrict u v h.1 (by omega) s

end ClockNetwork.LastWindow
end

-- ClockLastWindowGauge.lean

/-!
A common phase on the step changes lag k by its kth power. Neither rays nor triangle phases depend on it. When the first allowed lag vanishes, put the next lag on the positive axis instead.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

def adjust (w : ℂ) (f : ℕ → X → ℂ) (i : ℕ) := w^i • f i

theorem cancel (p : Complex.normSq w = 1) (i : ℕ) : conj (w^i) * w^i = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self,map_pow,p,one_pow,Complex.ofReal_one]

theorem adjusted (u : Orbit f) (p : Complex.normSq w = 1) : Orbit (adjust w f) := by
  constructor
  · intro i
    rw [adjust,dot_scale_l,dot_scale_r,u.normal,mul_one,cancel p]
  intro k i j
  simp only [adjust,dot_scale_l,dot_scale_r,u.shift,pow_add,map_mul]
  linear_combination conj (w^i) * w^j * dot (f i) (f j) * (cancel p k)

theorem shifted (w : ℂ) (f : ℕ → X → ℂ) (i : ℕ) :
    lag (adjust w f) i = w^i * lag f i := by
  rw [SignWindow.lag,adjust,adjust,pow_zero,one_smul,dot_scale_r]
  rfl

theorem unchanged (p : Complex.normSq w = 1) (f : ℕ → X → ℂ) (i j : ℕ) :
    triangle (adjust w f) i j = triangle f i j := by
  rw [triangle,triangle,shifted,shifted,shifted,map_mul]
  have e := cancel p (i+j)
  rw [pow_add] at e
  rw [pow_add]
  linear_combination lag f i * lag f j * conj (lag f (i+j)) * e

theorem turn_real (z : ℂ) (p : 0 < t) :
    ∃ w : ℂ, Complex.normSq w = 1 ∧ w^t * z = (‖z‖ : ℂ) := by
  have h : (t:ℝ) ≠ 0 := by positivity
  refine ⟨ToneRead.spin (-z.arg / t),?_,?_⟩
  · rw [Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow]
  rw [ToneRead.power,mul_div_cancel₀ _ h,← ToneRead.conj_spin]
  calc
    _ = conj (ToneRead.spin z.arg) * ((‖z‖ : ℂ) * ToneRead.spin z.arg) := by
      rw [ToneRead.polar]
    _ = _ := by
      rw [mul_left_comm,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
        ToneRead.unit,one_pow,Complex.ofReal_one,mul_one]

theorem choose_phase (g : Gap f t) (p : 0 < t) :
    ∃ w : ℂ, Complex.normSq w = 1 ∧ Gap (adjust w f) t ∧
      lag (adjust w f) t = (‖lag f t‖ : ℂ) ∧
      (‖lag f t‖ = 0 → (lag (adjust w f) (t+1)).im = 0) := by
  have gap (w : ℂ) : Gap (adjust w f) t := by
    intro i r h
    rw [shifted,g _ r h,mul_zero]
  by_cases z : lag f t = 0
  · obtain ⟨w,a,b⟩ := turn_real (lag f (t+1)) (show 0 < t+1 by omega)
    exact ⟨w,a,gap w,by simp [shifted,z],fun _ => by rw [shifted,b,Complex.ofReal_im]⟩
  obtain ⟨w,a,b⟩ := turn_real (lag f t) p
  exact ⟨w,a,gap w,(shifted ..).trans b,fun e => (z (norm_eq_zero.mp e)).elim⟩

end ClockNetwork.LastWindow
end

-- ClockLastWindowResiduals.lean

/-!
With all earlier lags zero, f₁ through fₜ are orthonormal. Subtract their projections from the two outer vectors. The residuals have equal squared norm, including the limits zero and one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

def left (f : ℕ → X → ℂ) (t : ℕ) (a : ℝ) := f 0 - (a:ℂ) • f t
def right (f : ℕ → X → ℂ) (t : ℕ) (a : ℝ) := f (t+1) - (a:ℂ) • f 1

theorem quiet (u : Orbit f) (g : Gap f t) (p : i < j) (q : j < i+t) :
    dot (f i) (f j) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p.le
  rw [stationary u]
  exact g _ (by omega) (by omega)

theorem left_zero (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < i) (q : i ≤ t) :
    dot (f i) (left f t a) = 0 := by
  rw [left,dot_sub_r,dot_scale_r]
  rcases q.eq_or_lt with rfl|l
  · rw [u.normal,← dual,show dot (f 0) (f i) = _ from e,Complex.conj_ofReal,mul_one,sub_self]
  rw [← dual,quiet u g p (by omega),map_zero,quiet u g l (by omega),mul_zero,sub_zero]

theorem right_zero (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < i) (q : i ≤ t) :
    dot (f i) (right f t a) = 0 := by
  rw [right,dot_sub_r,dot_scale_r]
  rcases eq_or_lt_of_le (show 1 ≤ i from p) with rfl|l
  · rw [show t+1 = 1+t by omega,stationary u,e,u.normal,mul_one,sub_self]
  rw [quiet u g (by omega) (by omega),← dual,quiet u g l (by omega),map_zero,mul_zero,sub_zero]

theorem left_size (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < t) :
    dot (left f t a) (left f t a) = 1 - (a:ℂ)^2 ∧
    dot (f 0) (left f t a) = 1 - (a:ℂ)^2 := by
  have h : dot (f 0) (left f t a) = 1 - (a:ℂ)^2 := by
    rw [left,dot_sub_r,dot_scale_r,u.normal,show dot (f 0) (f t) = _ from e,pow_two]
  refine ⟨?_,h⟩
  change dot (f 0 - (a:ℂ) • f t) _ = _
  rw [dot_sub_l,dot_scale_l,left_zero u g e p le_rfl,mul_zero,sub_zero,h]

theorem right_size (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < t) :
    dot (right f t a) (right f t a) = 1 - (a:ℂ)^2 := by
  change dot (f (t+1) - (a:ℂ) • f 1) _ = _
  rw [dot_sub_l,dot_scale_l,right_zero u g e one_pos p,mul_zero,sub_zero,right,
    dot_sub_r,dot_scale_r,u.normal,← dual,show t+1 = 1+t by omega,stationary u,e,
    Complex.conj_ofReal,pow_two]

end ClockNetwork.LastWindow
end

-- ClockLastWindowLine.lean

/-!
Subtract a multiple of the left residual to kill the remaining coordinate. The dimension budget forces the difference to vanish. This works for noncyclic initial states too.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem zero_vector (e : dot x x = 0) : x = 0 := by
  rw [dot_self,Complex.ofReal_eq_zero,weight_zero] at e
  exact e

theorem no_room (u : Orbit f) (h : Fintype.card X ≤ t+1) (p : 0 < t) (a : ℝ) (z : ℂ)
    (w : ∀ i ≤ t, dot (f i) (right f t a - z • left f t a) = 0) :
    right f t a = z • left f t a := by
  let y := right f t a - z • left f t a
  have b (i : ℕ) (e : i ≤ t) : dot y (f i) = 0 := by
    rw [← dual,show dot (f i) y = 0 from w _ e,map_zero]
  have c := past u h (x:=y) (le_refl (t+1)) (fun i e _ => b i (by omega))
  apply sub_eq_zero.mp
  change y = 0
  apply zero_vector
  change dot y (right f t a - z • left f t a) = 0
  have l : dot y (f 1) = 0 := b _ p
  rw [dot_sub_r,dot_scale_r,right,left,dot_sub_r,dot_sub_r,dot_scale_r,dot_scale_r,
    b 0 (by omega),b t le_rfl,c,l]
  ring

theorem collinear (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < t)
    (h : Fintype.card X ≤ t+1) (w : 1 - (a:ℂ)^2 ≠ 0) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ right f t a = z • left f t a := by
  let z := dot (f 0) (right f t a) / (1 - (a:ℂ)^2)
  have v : right f t a = z • left f t a := by
    apply no_room u h p
    intro i q
    rw [dot_sub_r,dot_scale_r]
    rcases Nat.eq_zero_or_pos i with rfl|i₀
    · rw [(left_size u g e p).2,show z * (1 - (a:ℂ)^2) = _ from div_mul_cancel₀ _ w,sub_self]
    rw [left_zero u g e i₀ q,right_zero u g e i₀ q,mul_zero,sub_zero]
  refine ⟨z,?_,v⟩
  have k := right_size u g e p
  rw [v,dot_scale_l,dot_scale_r,(left_size u g e p).1,← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self] at k
  exact Complex.ofReal_injective (show (Complex.normSq z:ℂ) = (1:ℝ) by
    rw [Complex.ofReal_one]
    exact mul_right_cancel₀ w (k.trans (one_mul _).symm))

end ClockNetwork.LastWindow
end

-- ClockLastWindowSplitter.lean

/-!
The end relation has exactly one splitter parameter and one unit phase. At zero coupling the phase is free. At zero return it can be made real by the earlier choice of gauge.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

structure Split (f : ℕ → X → ℂ) (t : ℕ) (a b : ℝ) (z : ℂ) : Prop where
  gap : Gap f t
  echo : lag f t = (a:ℂ)
  leak : 0 ≤ b
  norm : a^2+b^2=1
  unit : Complex.normSq z = 1
  edge : right f t a = z • left f t a
  endpoint : a = 0 ∨ b = 0 → conj z = z

theorem parameters (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < t)
    (h : Fintype.card X ≤ t+1) (r : a = 0 → (lag f (t+1)).im = 0) :
    ∃ b z, Split f t a b z := by
  have j := (left_size u g e p).1
  have v := right_size u g e p
  have c : 0 ≤ 1-a^2 := by
    rw [dot_self,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub] at j
    rw [← Complex.ofReal_injective j]
    exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  let b := Real.sqrt (1-a^2)
  have m : 0 ≤ b := Real.sqrt_nonneg _
  have y : b^2 = 1-a^2 := Real.sq_sqrt c
  have k : a^2+b^2 = 1 := by linarith
  have d : (b:ℂ)^2 = 1 - (a:ℂ)^2 := by exact_mod_cast y
  by_cases l : b = 0
  · rw [← d,l,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)] at j v
    exact ⟨b,1,g,e,m,k,map_one _,by rw [zero_vector v,zero_vector j,smul_zero],
      fun _ => map_one _⟩
  obtain ⟨z,fz,q⟩ := collinear u g e p h (by rw [← d]; exact pow_ne_zero _ (by exact_mod_cast l))
  refine ⟨b,z,g,e,m,k,fz,q,fun t₀ => ?_⟩
  have a₀ := t₀.resolve_right l
  have h₀ : lag f (t+1) = z := by
    simp only [right,left,a₀,Complex.ofReal_zero,zero_smul,sub_zero] at q
    rw [SignWindow.lag,q,dot_scale_r,u.normal,mul_one]
  have i := r a₀
  rw [h₀] at i
  exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im,i,neg_zero])

theorem Split.next (s : Split f t a b z) :
    f (t+1) = (a:ℂ) • f 1 + z • (f 0 - (a:ℂ) • f t) := by
  rw [add_comm ((a:ℂ) • f 1)]
  exact sub_eq_iff_eq_add.mp s.edge

end ClockNetwork.LastWindow
end

-- ClockLastWindowRecurrence.lean

/-!
Shift the vector relation by any number of dates, then take the overlap with the start. The resulting recurrence identifies every lag, well beyond the observation window.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem Split.translate (s : Split f t a b z) (u : Orbit f) (j : ℕ) :
    f (t+(j+1)) = (a:ℂ) • f (j+1) + z • (f j - (a:ℂ) • f (t+j)) := by
  obtain ⟨V,_,h⟩ := SignWindow.move u (t+2) j
  have p (i : ℕ) (l : i < t+2) : V *ᵥ f i = f (j+i) := h ⟨i,l⟩
  have r := congrArg (fun y => V *ᵥ y) s.next
  dsimp only at r
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_sub,
    Matrix.mulVec_smul,p _ (by omega),p 1 (by omega),p 0 (by omega),p t (by omega),
    add_zero,show j+(t+1) = t+(j+1) by omega,show j+t = t+j by omega] at r
  exact r

theorem Split.recurrence (s : Split f t a b z) (u : Orbit f) (j : ℕ) :
    lag f (t+(j+1)) = (a:ℂ) * lag f (j+1) + z * (lag f j - (a:ℂ) * lag f (t+j)) := by
  unfold SignWindow.lag
  rw [s.translate u,dot_add_r,dot_scale_r,dot_scale_r,dot_sub_r,dot_scale_r]

theorem Split.all_lags (s : Split f (n+1) a b z) (u : Orbit f) (i : ℕ) :
    lag f i = LateSign.echo n a b z i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_trichotomy i (n+1) with r|rfl|r
    · rcases Nat.eq_zero_or_pos i with rfl|p
      · rw [LateSign.initial]
        exact u.normal 0
      rw [s.gap _ p r,LateSign.empty p (show i ≤ n by omega)]
    · exact s.echo.trans (LateSign.return_value ..).symm
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show n+2 ≤ i by omega)
    have w := LateSign.recurrence n j s.norm z
    dsimp only at w
    rw [show i = n+1+(j+1) by omega,s.recurrence u,w,
      ih (j+1) (by omega),ih j (by omega),ih (n+1+j) (by omega)]

end ClockNetwork.LastWindow
end

-- ClockLastWindowModel.lean

/-!
Every orbit with the forced zeros has exactly the return amplitudes of the explicit splitter, up to one phase per step. This is an identity of all lags, independent of support dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

structure Coordinates (f : ℕ → X → ℂ) (n : ℕ) (w : ℂ) (a b : ℝ) (z : ℂ) : Prop where
  source : Orbit f
  phase : Complex.normSq w = 1
  first : a = ‖lag f (n+1)‖
  law : Split (adjust w f) (n+1) a b z

theorem model (u : Orbit f) (h : Fintype.card X ≤ n+2) (q : Gap f (n+1)) :
    ∃ w a b z, Coordinates f n w a b z := by
  obtain ⟨w,p,g,e,i⟩ := choose_phase q (by omega)
  obtain ⟨b,z,r⟩ := parameters (adjusted u p) g e (by omega) h i
  exact ⟨w,_,b,z,u,p,rfl,r⟩

theorem Coordinates.nonneg (c : Coordinates f n w a b z) : 0 ≤ a :=
  c.first.symm ▸ norm_nonneg _

theorem Coordinates.lags (c : Coordinates f n w a b z) (i : ℕ) :
    w^i * lag f i = echo n a b z i :=
  (shifted ..).symm.trans (c.law.all_lags (adjusted c.source c.phase) i)

theorem Coordinates.triangles (c : Coordinates f n w a b z) (i j : ℕ) :
    triangle f i j = triangle (LateSign.orbit n a b z) i j := by
  rw [← unchanged c.phase,triangle,triangle,shifted,shifted,shifted,c.lags,c.lags,c.lags]
  rfl

theorem Coordinates.signal (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| = b^2 * a^(n+2) * |(z^(n+1)).im| := by
  rw [c.triangles,LateSign.signal n c.law.norm z,abs_of_nonneg c.nonneg]

theorem Coordinates.real_phase (c : Coordinates f n w a b z)
    (h : (triangle f (n+1) (n+1)).im = 0) : conj (z^(n+1)) = z^(n+1) := by
  by_cases r : a = 0 ∨ b = 0
  · rw [map_pow,c.law.endpoint r]
  push Not at r
  have v := c.signal
  rw [h,abs_zero,eq_comm] at v
  have y := (mul_eq_zero.mp v).resolve_left
    (mul_ne_zero (pow_ne_zero _ r.2) (pow_ne_zero _ r.1))
  have l := abs_eq_zero.mp y
  exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im,l,neg_zero])

end ClockNetwork.LastWindow
end

-- ClockLastWindowReal.lean

/-!
If the accumulated phase is real, all the return amplitudes become real in a single further choice of step phase. The proof uses the recurrence at all lags.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem periodic (k : Complex.normSq z = 1) (e : conj (z^t) = z^t) :
    (z^2)^t = 1 := by
  rw [← pow_mul,mul_comm, pow_mul,pow_two]
  exact (show z^t * z^t = 1 by simpa only [e] using cancel k t)

theorem real_lags (h : a^2+b^2 = 1) (k : Complex.normSq z = 1)
    (e : conj (z^(n+1)) = z^(n+1)) (i : ℕ) :
    echo n a b z i = (z^2)^i * conj (echo n a b z i) := by
  have p := periodic k e
  have j₀ : z^2 * conj z = z := by
    rw [pow_two,mul_assoc,Complex.mul_conj,k,Complex.ofReal_one,mul_one]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_trichotomy i (n+1) with r|rfl|r
    · rcases Nat.eq_zero_or_pos i with rfl|q
      · rw [LateSign.initial,pow_zero,map_one,one_mul]
      rw [LateSign.empty q (show i ≤ n by omega),map_zero,mul_zero]
    · rw [LateSign.return_value,p,Complex.conj_ofReal,one_mul]
    obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le (show n+2 ≤ i by omega)
    have v := LateSign.recurrence n j h z
    dsimp only at v
    have t := ih (n+1+j) (by omega)
    rw [pow_add,p,one_mul] at t
    rw [show i = n+1+(j+1) by omega,v,pow_add,p,one_mul,
      map_add,map_mul,map_mul,map_sub,map_mul,Complex.conj_ofReal]
    have d : (z^2)^(j+1) * conj z = z * (z^2)^j := by
      rw [pow_succ,mul_assoc,j₀,mul_comm]
    have r₁ := ih (j+1) (by omega)
    have r₂ := ih j (by omega)
    rw [mul_add,← mul_assoc _ (conj z),d,mul_left_comm _ (a:ℂ),← r₁,
      mul_assoc z ((z^2)^j),mul_sub ((z^2)^j),← r₂,mul_left_comm ((z^2)^j) (a:ℂ),← t]

end ClockNetwork.LastWindow
end

-- ClockLastWindowAlign.lean

/-!
Transfer a phase matching rule for the model to an arbitrary pair of mirror orbits. Losing the common step phase has no effect on any selected list of rays.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

def Align (F c : ℕ → ℂ) (m : ℕ) :=
  (∀ i, Complex.normSq (c i) = 1) ∧
    ∀ i j, i+j < m → F j = conj (c i) * c (i+j) * conj (F j)

def remove (w : ℂ) (c : ℕ → ℂ) (i : ℕ) := conj (w^i)^2 * c i

theorem transform (k : Complex.normSq w = 1) (c : ℕ → ℂ) (i j : ℕ) :
    conj (remove w c i) * remove w c (i+j) =
      conj (w^j)^2 * (conj (c i) * c (i+j)) := by
  simp only [remove,map_mul,map_pow,starRingEnd_self_apply,pow_add]
  have e := cancel k i
  rw [map_pow] at e
  linear_combination (conj w ^ j)^2 * (conj (c i) * c (i+j)) *
    ((conj w)^i * w^i + 1) * e

theorem pull (k : Complex.normSq w = 1) {u r : ℂ} (i : ℕ)
    (e : w^i * u = r * conj (w^i * u)) :
    u = (conj (w^i)^2 * r) * conj u := by
  rw [map_mul] at e
  linear_combination conj (w^i) * e - u * (cancel k i)

theorem Coordinates.align (h : Coordinates f n w a b z) (v : Orbit g) (r : Mirror f g)
    (p : Align (echo n a b z) c m) : Initial m f g (remove w c) := by
  have e (i j : ℕ) (q : i+j < m) : Agrees f g (remove w c) i (i+j) := by
    have t := p.2 i j q
    rw [← h.lags] at t
    rw [lag_eq h.source v,show lag g j = conj (lag f j) from r 0 j,transform h.phase]
    exact pull h.phase j t
  refine ⟨fun i => ?_,?_⟩
  · simp only [remove,map_mul,map_pow,Complex.normSq_conj,h.phase,p.1,one_pow,mul_one]
  intro i l j y
  rcases le_total i j with d|d
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
    exact e _ _ y
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
  exact other (e _ _ l)

end ClockNetwork.LastWindow
end

-- ClockLastWindowSilent.lean

/-!
The model masks every prefix short of the endpoint. A zero endpoint triangle masks every length. The same claims therefore hold without a prescribed basis, even for unused dimensions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem early_model (h : a^2+b^2=1) (k : Complex.normSq z = 1)
    (p : m ≤ 2*(n+1)) : Align (echo n a b z) (LateSign.correction (n+1) z) m := by
  have a₀ := LateSign.phases h k p
  refine ⟨a₀.1,fun i j r => ?_⟩
  have b₀ := (lag_eq (LateSign.source n h k)
    (opposite (LateSign.valid n h k) (LateSign.ready n))).mp
      (a₀.2 i (by omega) (i+j) r)
  rw [backwards] at b₀
  exact b₀

theorem silent_model (h : a^2+b^2=1) (k : Complex.normSq z = 1)
    (e : conj (z^(n+1)) = z^(n+1)) (m : ℕ) :
    Align (echo n a b z) (fun i => (z^2)^i) m := by
  refine ⟨fun i => by rw [map_pow,map_pow,k,one_pow,one_pow],fun i j _ => ?_⟩
  dsimp only
  rw [pow_add,← mul_assoc,cancel (by rw [map_pow,k,one_pow] : Complex.normSq (z^2) = 1),
    one_mul]
  exact real_lags h k e j

theorem early (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ n+2) (q : Gap f (n+1)) : ¬Window f g (2*(n+1)) := by
  obtain ⟨_,_,_,_,c⟩ := model u h q
  exact (phase_match u v).mpr ⟨_,c.align v r
    (early_model c.law.norm c.law.unit le_rfl)⟩

theorem forever (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ n+2) (q : Gap f (n+1))
    (e : (triangle f (n+1) (n+1)).im = 0) : RayFrame.Same f g := by
  obtain ⟨_,_,_,_,c⟩ := model u h q
  by_contra a₀
  have j := (SignWindow.universal u v h (by omega)).mpr a₀
  exact (phase_match u v).mpr ⟨_,c.align v r
    (silent_model c.law.norm c.law.unit (c.real_phase e) _)⟩ j

end ClockNetwork.LastWindow
end

-- ClockLastWindowResult.lean

/-!
Full equality case of the universal length bound, with a directly observable overlap test and its equivalent threshold at every prefix length.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem classification (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ t+1) (p : 0 < t) :
    Delayed f g t ↔ Witness f t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  constructor
  · intro a
    have q := required u v h a
    exact ⟨q,fun e => adverse (forever u v r h q e) _ a.2⟩
  rintro ⟨q,e⟩
  exact ⟨early u v r h q,LateSign.reveal u v r (by omega) e⟩

theorem clock (h : BasisChange U) (e : dot x x = 1)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) :
    let t := d-1
    let F := lag (SignWindow.run U x)
    (¬Direction U x (2*t) ∧ Direction U x (2*t+1)) ↔
      (∀ k, 0 < k → k < t → F k = 0) ∧ (F t ^ 2 * conj (F (2*t))).im ≠ 0 := by
  dsimp only
  have c := classification (SignWindow.clock h e) (opposite h e) (mirror h e)
    (t:=d-1) (by omega) (by omega)
  simpa only [Delayed,Direction,Witness,Gap,triangle,pow_two,two_mul] using c

theorem threshold (h : BasisChange U) (e : dot x x = 1)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) :
    (∀ m, Direction U x m ↔ 2*d-1 ≤ m) ↔ Witness (SignWindow.run U x) (d-1) := by
  rw [← classification (SignWindow.clock h e) (opposite h e) (mirror h e)
    (by omega) (by omega),cutoff (SignWindow.clock h e) (opposite h e),
    show 2*(d-1)+1 = 2*d-1 by omega]
  rfl

theorem dichotomy (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ t+1) (p : 0 < t) (q : Gap f t) :
    RayFrame.Same f g ↔ (triangle f t t).im = 0 := by
  constructor
  · intro s
    by_contra a
    exact adverse s _ ((classification u v r h p).mpr ⟨q,a⟩).2
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact forever u v r h q

end ClockNetwork.LastWindow
end

-- ClockLastWindowSelection.lean

/-!
The lower bound is a span obstruction. All dates in any translated shorter window can be aligned at once. Selecting, reordering or repeating them cannot yield a uniform advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem align_prefix (u : Orbit f) (v : Orbit g) (a : ¬Window f g m)
    {I : Type} [Fintype I] (j : I → ℕ) (h : ∀ i, j i < m) (l : ℕ) :
    RayFrame.Same (fun i => f (l+j i)) (fun i => g (l+j i)) := by
  obtain ⟨c,w,r⟩ := (phase_match u v).mp a
  apply RayFrame.align (c:=c ∘ j)
  refine ⟨fun i => w _,fun i k => ?_⟩
  rw [u.shift,v.shift]
  exact r _ (h i) _ (h k)

theorem selected (u : Orbit f) (v : Orbit g) (a : Delayed f g t)
    {I : Type} [Fintype I] (j : I → ℕ) (h : ∀ i, j i < 2*t) (l : ℕ)
    (M : Operator (I → X)) :
    ∃ W, BasisChange W ∧
      RayFrame.chance M (fun i => f (l+j i)) (fun i => g (l+j i)) W ≤ 1/2 :=
  RayFrame.blocked (align_prefix u v a.1 j h l) M

theorem response (u : Orbit f) (v : Orbit g) (a : Delayed f g t)
    (D : (Fin (2*t) → Mat X) → ℝ) (s : Continuous D) :
    ∃ W, BasisChange W ∧
      RayFrame.rate D (sectionOf f (2*t)) (sectionOf g (2*t)) W ≤ 1/2 := by
  apply RayFrame.obstruction _ s
  exact not_not.mp (fun d => a.1 ((RayFrame.criterion (cut u _) (cut v _)).mpr d))

theorem no_information (h : BasisChange U) (e : dot x x = 1)
    (p : ∀ m, Direction U x m ↔ 2*t+1 ≤ m)
    {I : Type} [Fintype I] (j : I → ℕ) (k : ∀ i, j i < 2*t) (M : Operator (I → X)) :
    ∃ W, BasisChange W ∧ RayFrame.chance M ((SignWindow.run U x) ∘ j)
      ((SignWindow.run Uᴴ x) ∘ j) W ≤ 1/2 := by
  have r := (cutoff (SignWindow.clock h e) (opposite h e)).mpr p
  simpa only [zero_add,Function.comp_def] using
    selected (SignWindow.clock h e) (opposite h e) r j k 0 M

end ClockNetwork.LastWindow
end

-- ClockLastWindowOperational.lean

/-!
A clock meeting the criterion can be read by one fixed sharp conserving test on three inputs. On its stationary realization no choice of earlier dates wins, at any fixed common real origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

open LateSign (sample)
open UnitaryClock (Model total)
open ShellSign (dates outcome)

theorem endpoint (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ t+1) (p : 0 < t) (q : Delayed f g t) :
    let s := 1/2 + |(triangle f t t).im|/Real.sqrt 3
    1/2 < s ∧ CycleMaximum.Exact (sample f t t) (sample g t t) s := by
  have j := ((classification u v r h p).mp q).2
  refine ⟨lt_add_of_pos_right _ ?_,LateSign.odds u v r t t⟩
  exact div_pos (abs_pos.mpr j) (by positivity)

theorem shell (h : BasisChange U) (e : dot x x = 1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) :
    (∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) ↔ Witness (SignWindow.run U x) (d-1) := by
  simp only [ShellSign.integer C e]
  exact threshold h e d₀ p

theorem shell_early (h : BasisChange U) (e : dot x x = 1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : Witness (SignWindow.run U x) (d-1))
    {I : Type} [Fintype I] (j : I → ℕ) (k : ∀ i, j i < 2*(d-1))
    (l : ℕ) (s : ℝ) (M : Operator (I → X × X)) :
    ∃ W, ShellSign.Allowed (total C) W ∧
      outcome C x (dates (fun i => l+j i)) (-dates (fun i => l+j i)) M s W ≤ 1/2 := by
  have u := SignWindow.clock h e
  have v := opposite h e
  have r := ((classification u v (mirror h e) (by omega) (by omega)).mpr q).1
  apply ShellSign.bad e _ s M
  rw [ShellSign.discrete C e]
  exact RayFrame.excludes (align_prefix u v r j k l)

end ClockNetwork.LastWindow
end
