import Direction.Classification

-- ClockLastSignalDates.lean

/-!
Any labelled triple, including unsorted and repeated dates, has an exact minimax success probability given by the imaginary part of one product.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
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
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def mark (f : ℕ → X → ℂ) (i j k : ℕ) :=
  dot (f i) (f j) * dot (f j) (f k) * dot (f k) (f i)

def signal (f : ℕ → X → ℂ) (i j k : ℕ) := |(mark f i j k).im|

def inputs (f : ℕ → X → ℂ) (i j k : ℕ) :=
  CycleProbe.copies (ray (f i)) (ray (f j)) (ray (f k))

def success (f : ℕ → X → ℂ) (i j k : ℕ) := 1/2 + signal f i j k / Real.sqrt 3

theorem phase (f : ℕ → X → ℂ) (i j k : ℕ) :
    CycleProbe.phase (ray (f i)) (ray (f j)) (ray (f k)) = mark f i j k := by
  rw [CycleProbe.phase,SpreadPair.trace_vectors]
  rfl

theorem reflected (r : Mirror f g) (i j k : ℕ) :
    mark g i j k = conj (mark f i j k) := by
  simp only [mark,r _ _,map_mul]

theorem optimum (u : Orbit f) (v : Orbit g) (r : Mirror f g) (i j k : ℕ) :
    CycleMaximum.Exact (inputs f i j k) (inputs g i j k) (success f i j k) := by
  have e := FrameOrder.products (LateSign.prepared u i) (LateSign.prepared u j)
    (LateSign.prepared u k) (LateSign.prepared v i) (LateSign.prepared v j)
    (LateSign.prepared v k) (LateSign.same_pairs r i j) (LateSign.same_pairs r j k)
    (LateSign.same_pairs r i k)
  rw [phase,phase,reflected r,FrameOrder.imaginary_axis] at e
  exact e

theorem rotate (f : ℕ → X → ℂ) (i j k : ℕ) :
    signal f i j k = signal f j k i := by
  have h : mark f i j k = mark f j k i := by unfold mark; ring
  rw [signal,signal,h]

theorem swap (f : ℕ → X → ℂ) (i j k : ℕ) :
    signal f i j k = signal f j i k := by
  have h : mark f j i k = conj (mark f i j k) := by
    simp only [mark,map_mul,dual]
    ring
  rw [signal,signal,h,Complex.conj_im,abs_neg]

theorem translate (u : Orbit f) (s i j k : ℕ) :
    mark f (s+i) (s+j) (s+k) = mark f i j k := by
  simp only [mark,u.shift]

theorem center (u : Orbit f) (s t : ℕ) :
    signal f s (s+t) (s+2*t) = |(triangle f t t).im| := by
  have h := translate u s 0 t (t+t)
  rw [add_zero,← two_mul] at h
  rw [signal,h,LateSign.edges u,← two_mul]
  rfl

end ClockNetwork.LastSignal
end

-- ClockLastSignalPlacement.lean

/-!
With all short lags zero, an informative triple in a first complete window must occupy the endpoints and the midpoint. The condition is symmetric in the port labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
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
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def Covers (s t i j k : ℕ) :=
  (i=s ∨ j=s ∨ k=s) ∧ (i=s+t ∨ j=s+t ∨ k=s+t) ∧
  (i=s+2*t ∨ j=s+2*t ∨ k=s+2*t)

theorem repeated (u : Orbit f) (i j : ℕ) : signal f i i j = 0 := by
  rw [signal,mark,u.normal,one_mul,← dual (f i) (f j),Complex.mul_conj,
    Complex.ofReal_im,abs_zero]

theorem short (u : Orbit f) (q : Gap f t) (r : i ≤ j) (h : j < i+t) (k : ℕ) :
    signal f i j k = 0 := by
  rcases r.eq_or_lt with rfl|e
  · exact repeated u _ _
  rw [signal,mark,LastWindow.quiet u q e h,zero_mul,zero_mul,Complex.zero_im,abs_zero]

open scoped Classical

theorem ordered (u : Orbit f) (q : Gap f t) (p : 0 < t)
    (l : s ≤ i) (r : i ≤ j) (g : j ≤ k) (h : k ≤ s+2*t) :
    signal f i j k = if Covers s t i j k then |(triangle f t t).im| else 0 := by
  rcases lt_or_ge j (i+t) with a|a
  · rw [if_neg (by unfold Covers; omega),short u q r a]
  rcases lt_or_ge k (j+t) with b|b
  · rw [if_neg (by unfold Covers; omega),rotate,short u q g b]
  rw [if_pos (by unfold Covers; omega),show i=s by omega,
    show j=s+t by omega,show k=s+2*t by omega,center u]

theorem placement (u : Orbit f) (q : Gap f t) (p : 0 < t)
    (a : i ∈ Set.Icc s (s+2*t)) (b : j ∈ Set.Icc s (s+2*t)) (c : k ∈ Set.Icc s (s+2*t)) :
    signal f i j k = if Covers s t i j k then |(triangle f t t).im| else 0 := by
  have rot (i j k : ℕ) : Covers s t i j k = Covers s t j k i := by
    apply propext; unfold Covers; omega
  have sw (i j k : ℕ) : Covers s t i j k = Covers s t j i k := by
    apply propext; unfold Covers; omega
  rcases le_total i j with r|r
  · rcases le_total j k with l|l
    · exact ordered u q p a.1 r l c.2
    rcases le_total k i with e|e
    · rw [rotate,rot,rotate,rot]
      exact ordered u q p c.1 e r b.2
    rw [rotate,rot,swap,sw,rotate,rot,rotate,rot]
    exact ordered u q p a.1 e l b.2
  rcases le_total i k with l|l
  · rw [swap,sw]
    exact ordered u q p b.1 r l c.2
  rcases le_total j k with e|e
  · rw [rotate,rot]
    exact ordered u q p b.1 e l a.2
  rw [rotate,rot,swap,sw]
  exact ordered u q p c.1 e r a.2

end ClockNetwork.LastSignal
end

-- ClockLastSignalDeficit.lean

/-!
Keep the nonnegative remainder in the scalar optimization. It quantifies the loss for every positive first return away from its unique optimal magnitude.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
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
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def penalty (d : ℕ) (a : ℝ) := (a-stay d)^2 * (a+2*stay d) * a^(d-1)

theorem remainder (p : 0 < d) (x : ℝ) (w : 0 < x) :
    (1-x^2) * x^d + penalty d x ≤ peak d := by
  obtain ⟨u,_,h,k⟩ := LateSign.tuning p
  have j : (1-x^2)*x + (x-stay d)^2 * (x+2*stay d) =
      leak d ^ 2 * (1 + d * (stay d / x - 1))*x := by
    rw [mul_assoc,add_mul,one_mul,mul_assoc,sub_mul (stay d / x),div_mul_cancel₀ _ w.ne',one_mul]
    linear_combination -x * h + (x-stay d) * k
  have b := one_add_mul_le_pow (show -2 ≤ stay d / x - 1 by
    linarith [show 0 < stay d / x by positivity]) d
  have t : x*x^(d-1) = x^d := by rw [← pow_succ',Nat.sub_add_cancel p]
  calc
    _ = leak d ^ 2 * (1 + d * (stay d / x - 1)) * x^d := by
      have e := congrArg (· * x^(d-1)) j
      dsimp only at e
      rwa [add_mul,mul_assoc (1-x^2),mul_assoc (leak d ^ 2 * _),t] at e
    _ ≤ leak d ^ 2 * (1 + (stay d / x - 1))^d * x^d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg _)) (by positivity)
    _ = _ := by
      rw [add_sub_cancel,mul_assoc,← mul_pow,div_mul_cancel₀ _ w.ne']
      rfl

theorem positive (p : 0 < d) : 0 < peak d := by
  obtain ⟨a,b,_⟩ := LateSign.tuning p
  unfold LateSign.peak
  positivity

theorem strict (p : 0 < d) (x : ℝ) (w : 0 ≤ x) (e : x ≠ stay d) :
    (1-x^2) * x^d < peak d := by
  rcases w.eq_or_lt with rfl|q
  · rw [zero_pow p.ne',mul_zero]
    exact positive p
  have g := (LateSign.tuning p).1
  have j : 0 < (x-stay d)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr e)
  have h : 0 < penalty d x := by unfold penalty; positivity
  exact (lt_add_of_pos_right _ h).trans_le (remainder p x q)

end ClockNetwork.LastSignal
end

-- ClockLastSignalPhase.lean

/-!
A unit number has imaginary part of magnitude one precisely at the two points in quadrature. At the universal optimum the first-return magnitude must also attain its unique scalar maximum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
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
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

theorem vertical (h : Complex.normSq z = 1) : |z.im| = 1 ↔ z = Complex.I ∨ z = -Complex.I := by
  constructor
  · intro j
    rw [Complex.normSq_apply] at h
    have r : z.re = 0 := by nlinarith [sq_abs z.im]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp j with k|k
    · exact Or.inl (Complex.ext r k)
    exact Or.inr (Complex.ext (by simp [r]) (by simp [k]))
  rintro (rfl|rfl) <;> simp

theorem vertical_bound (h : Complex.normSq z = 1) : |z.im| ≤ 1 := by
  have e := Complex.abs_im_le_norm z
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith

theorem envelope (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| ≤ (1-a^2) * a^(n+2) := by
  have j := c.nonneg
  rw [c.signal,show 1-a^2=b^2 by linarith [c.law.norm]]
  exact mul_le_of_le_one_right (by positivity)
    (vertical_bound (by rw [map_pow,c.law.unit,one_pow]))

theorem maximum (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| ≤ LateSign.peak (n+2) :=
  (envelope c).trans (LateSign.bound (show 0 < n+2 by omega) a c.nonneg)

theorem tight (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| = LateSign.peak (n+2) ↔
      a = stay (n+2) ∧ b = leak (n+2) ∧
        (z^(n+1) = Complex.I ∨ z^(n+1) = -Complex.I) := by
  have q := vertical (z:=z^(n+1)) (by rw [map_pow,c.law.unit,one_pow])
  rw [← q]
  constructor
  · intro e
    have i : a = stay (n+2) := by
      by_contra d
      exact (strict (show 0 < n+2 by omega) _ c.nonneg d).not_ge (e ▸ envelope c)
    have v := LateSign.tuning (show 0 < n+2 by omega)
    have j : b = leak (n+2) := by
      have l := c.law.norm
      rw [i] at l
      nlinarith [v.2.2.1,v.2.1,c.law.leak]
    refine ⟨i,j,?_⟩
    rw [c.signal,i,j] at e
    have r := (positive (show 0 < n+2 by omega)).ne'
    exact mul_left_cancel₀ r (e.trans (mul_one _).symm)
  rintro ⟨i,j,k⟩
  rw [c.signal,i,j,k,mul_one]
  rfl

end ClockNetwork.LastSignal
end

-- ClockLastSignalCircle.lean

/-!
The complex endpoint triangle itself lies on a circle fixed by the dimension and the first-return modulus. This gives a phase-independent equality condition using only measured overlaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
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
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def radius (d : ℕ) (a : ℝ) := (1-a^2) * a^d

def axis (a : ℝ) : ℂ := (a:ℂ)^4

theorem splitter (n : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    triangle (LateSign.orbit n a b z) (n+1) (n+1) =
      axis a + (radius (n+2) a : ℂ) * ((-1:ℂ)^n * conj (z^(n+1))) := by
  change echo n a b z (n+1) * echo n a b z (n+1) * conj (echo n a b z _) = _
  rw [← two_mul,LateSign.final_echo n h,LateSign.return_value,axis,radius,
    show 1-a^2=b^2 by linarith,map_add,map_mul,map_mul,map_pow,map_pow,map_pow,map_neg,
    Complex.conj_ofReal,Complex.conj_ofReal]
  push_cast
  rw [neg_eq_neg_one_mul (a:ℂ),mul_pow,pow_add]
  ring

theorem circle (c : Coordinates f n w a b z) :
    ‖triangle f (n+1) (n+1) - axis a‖ = radius (n+2) a := by
  have p : ‖z‖ = 1 := by
    have e := c.law.unit
    rw [Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg z]
  have j : 0 ≤ radius (n+2) a := by
    have l := c.nonneg
    rw [radius,show 1-a^2=b^2 by linarith [c.law.norm]]
    positivity
  rw [c.triangles,splitter n c.law.norm,add_sub_cancel_left,norm_mul,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,Complex.norm_conj,norm_pow,p,one_pow,
    Complex.norm_real,Real.norm_of_nonneg j,one_mul,mul_one]

theorem center_re (a : ℝ) : (axis a).re = a^4 := by
  rw [axis,← Complex.ofReal_pow,Complex.ofReal_re]

theorem center_im (a : ℝ) : (axis a).im = 0 := by
  rw [axis,← Complex.ofReal_pow,Complex.ofReal_im]

theorem vertical_iff (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| = radius (n+2) a ↔
      (triangle f (n+1) (n+1)).re = a^4 := by
  rw [← circle c]
  let y := triangle f (n+1) (n+1) - axis a
  have e : ‖y‖^2 = y.re * y.re + y.im * y.im := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have l : y.re = (triangle f (n+1) (n+1)).re - a^4 := by
    simp [y,center_re]
  have p : y.im = (triangle f (n+1) (n+1)).im := by
    simp [y,center_im]
  rw [← p,← sub_eq_zero (a:=(triangle f (n+1) (n+1)).re),← l]
  change |y.im| = ‖y‖ ↔ y.re = 0
  constructor
  · intro h
    rw [← h,sq_abs] at e
    exact sq_eq_zero_iff.mp (by nlinarith)
  intro h
  nlinarith [sq_abs y.im,norm_nonneg y,abs_nonneg y.im]

end ClockNetwork.LastSignal
end

-- ClockLastSignalLocus.lean

/-!
For every allowed first-return modulus the entire circle is attained, including the collapsed boundary circles. The two real points are undetectable in the discrete experiment.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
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
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

theorem phase_choice (n : ℕ) (p : Complex.normSq w = 1) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ (-1 : ℂ)^n * conj (z^(n+1)) = w := by
  have v : ‖w‖ = 1 := by rw [Complex.normSq_eq_norm_sq] at p; nlinarith [norm_nonneg w]
  obtain ⟨z,k,h⟩ := LastWindow.turn_real (((-1:ℂ)^n) * w) (show 0 < n+1 by omega)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,v,one_mul,Complex.ofReal_one] at h
  have j : (-1:ℂ)^n * w = conj (z^(n+1)) := by
    calc
      _ = conj (z^(n+1)) * z^(n+1) * ((-1:ℂ)^n * w) := by
        rw [LastWindow.cancel k,one_mul]
      _ = _ := by rw [mul_assoc,h,mul_one]
  refine ⟨z,k,?_⟩
  rw [← j,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

theorem attain_circle (n : ℕ) (x₀ : 0 ≤ a) (x₁ : a ≤ 1) (p : Complex.normSq w = 1) :
    ∃ (U : Mat (LateSign.Space n)) (x : LateSign.Space n → ℂ),
      BasisChange U ∧ dot x x = 1 ∧ Gap (SignWindow.run U x) (n+1) ∧
      lag (SignWindow.run U x) (n+1) = (a:ℂ) ∧
      triangle (SignWindow.run U x) (n+1) (n+1) =
        axis a + (radius (n+2) a : ℂ) * w := by
  obtain ⟨z,k,e⟩ := phase_choice n p
  let b := Real.sqrt (1-a^2)
  have r : a^2+b^2=1 := by
    unfold b
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-a^2)]
    ring
  refine ⟨LateSign.step n a b z,LateSign.start n,LateSign.valid _ r k,LateSign.ready n,
    fun i j h => LateSign.quiet _ _ _ j (by omega),LateSign.returns ..,?_⟩
  exact (splitter n r z).trans (by rw [e])

theorem observable (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| = LateSign.peak (n+2) ↔
      ‖lag f (n+1)‖ = stay (n+2) ∧
      (triangle f (n+1) (n+1)).re = ‖lag f (n+1)‖^4 := by
  rw [← c.first,← vertical_iff c]
  have r (q : a = stay (n+2)) : radius (n+2) a = LateSign.peak (n+2) := by
    have e := (LateSign.tuning (show 0 < n+2 by omega)).2.2.1
    rw [radius,q,show 1-stay (n+2)^2 = leak (n+2)^2 by linarith]
    rfl
  constructor
  · intro e
    have h := ((tight c).mp e).1
    exact ⟨h,e.trans (r h).symm⟩
  rintro ⟨h,e⟩
  exact e.trans (r h)

end ClockNetwork.LastSignal
end

-- ClockLastSignalUniversal.lean

/-!
The complete first-window experiment with exactly three inputs. The upper bound is over all clocks attaining the cutoff and every choice of three dates, including repeats and shifts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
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
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def best (d : ℕ) := 1/2 + LateSign.peak d / Real.sqrt 3

def OptimalShape (f : ℕ → X → ℂ) (t : ℕ) :=
  ‖lag f t‖ = stay (t+1) ∧ (triangle f t t).re = ‖lag f t‖^4

theorem bound (u : Orbit f) (q : Gap f t) (p : 0 < t) (h : Fintype.card X ≤ t+1)
    (a : i ∈ Set.Icc s (s+2*t)) (b : j ∈ Set.Icc s (s+2*t)) (c : k ∈ Set.Icc s (s+2*t)) :
    signal f i j k ≤ LateSign.peak (t+1) ∧ (signal f i j k = LateSign.peak (t+1) ↔
      Covers s t i j k ∧ OptimalShape f t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨_,_,_,_,r⟩ := LastWindow.model u h q
  rw [placement u q p a b c]
  split
  · rename_i y
    rw [and_iff_right y]
    exact ⟨maximum r,observable r⟩
  rename_i y
  have v := positive (show 0 < n+1+1 by omega)
  exact ⟨v.le,iff_of_false v.ne (fun m => y m.1)⟩

theorem scores (u : Orbit f) (q : Gap f t) (p : 0 < t) (h : Fintype.card X ≤ t+1)
    (a : i ∈ Set.Icc s (s+2*t)) (b : j ∈ Set.Icc s (s+2*t)) (c : k ∈ Set.Icc s (s+2*t)) :
    success f i j k ≤ best (t+1) ∧ (success f i j k = best (t+1) ↔
      Covers s t i j k ∧ OptimalShape f t) := by
  have r : 0 < Real.sqrt 3 := by positivity
  rw [success,best,add_le_add_iff_left,div_le_div_iff_of_pos_right r,add_right_inj,
    div_left_inj' r.ne']
  exact bound u q p h a b c

theorem universal (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : Delayed f g (d-1))
    (a : i ∈ Set.Icc s (s+2*(d-1))) (b : j ∈ Set.Icc s (s+2*(d-1)))
    (c : k ∈ Set.Icc s (s+2*(d-1))) :
    CycleMaximum.Exact (inputs f i j k) (inputs g i j k) (success f i j k) ∧
    success f i j k ≤ best d ∧ (success f i j k = best d ↔
      Covers s (d-1) i j k ∧ OptimalShape f (d-1)) := by
  have l := LastWindow.required u v (by omega) q
  have y := scores u l (by omega) (by omega) a b c
  rw [show d-1+1 = d by omega] at y
  exact ⟨optimum u v r i j k,y⟩

theorem useful (u : Orbit f) (q : Witness f t) (p : 0 < t)
    (a : i ∈ Set.Icc s (s+2*t)) (b : j ∈ Set.Icc s (s+2*t)) (c : k ∈ Set.Icc s (s+2*t)) :
    1/2 < success f i j k ↔ Covers s t i j k := by
  rw [success,placement u q.1 p a b c,lt_add_iff_pos_right]
  have e := abs_pos.mpr q.2
  split <;> simp_all [show 0 < Real.sqrt 3 by positivity]

end ClockNetwork.LastSignal
end
