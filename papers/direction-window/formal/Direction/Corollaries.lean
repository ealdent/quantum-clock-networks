import Direction.Repeated



/-!
A conserving winner is in particular an effect. Conversely, if no conserving test wins then the two lists are projectively aligned, and every operator has an adverse frame. The two notions of a winning list therefore agree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : Y → X → ℂ}

theorem unrestricted (u : Normal f) (v : Normal g) :
    Beats f g ↔ ∃ M : Operator (Y → X), Effect M ∧
      ∀ U, BasisChange U → 1/2 < chance M f g U := by
  constructor
  · rintro ⟨M,h,w⟩
    exact ⟨M,h.1,w⟩
  rintro ⟨M,_,w⟩
  rw [criterion u v]
  intro s
  obtain ⟨U,h,e⟩ := blocked s M
  exact absurd (w U h) (not_lt.mpr e)

end ClockNetwork.RayFrame
end



/-!
For an orbit and its reverse the window predicate is the existence of any winning effect on the initial dates. A longer window inherits a win from a shorter one, since an alignment of the longer lists restricts to the shorter ones.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ} {n m : ℕ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)

theorem effect (h : BasisChange U) (e : dot x x=1) (n : ℕ) :
    Direction U x n ↔ ∃ M : Operator (Fin n → X), Effect M ∧
      ∀ W, BasisChange W →
        1/2 < chance M (sectionOf (run U x) n) (sectionOf (run Uᴴ x) n) W :=
  unrestricted (cut (clock h e) n) (cut (opposite h e) n)

theorem monotone (h : BasisChange U) (e : dot x x=1) (l : n ≤ m) (w : Direction U x n) :
    Direction U x m := by
  have a := clock h e
  have b := opposite h e
  rw [Direction,Window,criterion (cut a m) (cut b m)]
  rintro ⟨V,k,y⟩
  exact (criterion (cut a n) (cut b n)).mp w ⟨V,k,fun i => y ⟨i.val,lt_of_lt_of_le i.isLt l⟩⟩

end ClockNetwork.SignWindow
end



/-!
Let the first positive lags vanish up to the last admissible date. If the next lag has modulus zero or one, the closed product on the three central dates is real, so the two orbits are aligned and no selection of dates supports a winning operator. In the reduced coordinates the later lags and that product have closed forms. A continuous response on a translated selection of early dates also has an adverse frame.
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

theorem degenerate (h : BasisChange U) (e : dot x x=1) (k : Fintype.card X ≤ n+2)
    (q : Gap (run U x) (n+1))
    (r : ‖lag (run U x) (n+1)‖=0 ∨ ‖lag (run U x) (n+1)‖=1)
    {I : Type} [Fintype I] (j : I → ℕ) (M : Operator (I → X)) :
    ∃ W, BasisChange W ∧ chance M (run U x ∘ j) (run Uᴴ x ∘ j) W ≤ 1/2 := by
  have u := SignWindow.clock h e
  obtain ⟨w,a,b,z,c⟩ := model u k q
  have s : (triangle (run U x) (n+1) (n+1)).im=0 := by
    by_contra o
    obtain ⟨pa,pb,_⟩ := LastForm.interior c o
    have fa := c.first
    have nm := c.law.norm
    rcases r with r|r
    · rw [r] at fa
      linarith
    · rw [r] at fa
      subst fa
      nlinarith
  exact never (forever u (opposite h e) (mirror h e) k q s) j M

theorem Coordinates.late (c : Coordinates f n w a b z) (h : i+1 ≤ n) :
    w^(n+1+(i+1)) * lag f (n+1+(i+1)) = (b:ℂ)^2 * z * (-(a:ℂ) * z)^i := by
  rw [c.lags,LateSign.second c.law.norm z (by omega),LateSign.empty (by omega) h]
  ring

theorem Coordinates.final (c : Coordinates f n w a b z) :
    w^(2*(n+1)) * lag f (2*(n+1)) = (a:ℂ)^2 + (b:ℂ)^2 * z * (-(a:ℂ) * z)^n := by
  rw [c.lags,LateSign.final_echo n c.law.norm z]
  ring

theorem Coordinates.product (c : Coordinates f n w a b z) :
    triangle f (n+1) (n+1) =
      (a:ℂ)^4 + (-1)^n * (LastSignal.radius (n+2) a : ℂ) * conj (z^(n+1)) := by
  rw [c.triangles,LastSignal.splitter n c.law.norm z,LastSignal.axis]
  ring

theorem responses (u : Orbit f) (v : Orbit g) (o : Delayed f g t) {I : Type} [Fintype I]
    (j : I → ℕ) (h : ∀ i, j i < 2*t) (l : ℕ) {D : (I → Mat X) → ℝ} (s : Continuous D) :
    ∃ W, BasisChange W ∧ rate D (fun i => f (l+j i)) (fun i => g (l+j i)) W ≤ 1/2 :=
  obstruction (align_prefix u v o.1 j h l) s

end ClockNetwork.LastWindow
end



/-!
At a fixed interior first return, every point of the return circle belongs to a unitary clock. A nonreal point gives the full delay. A real point aligns the two orbits, so no selection of dates supports a winning operator. The delay persists while the product approaches the real axis. The optimal value on three dates is the same for a clock and its reverse, although the two are inequivalent at full delay.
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
variable {l s : ℕ} {ε : ℝ}

open LateSign (Space step turn start orbit)

theorem points (n : ℕ) (p : 0 < a) (q : a < 1) (h : Complex.normSq w=1) :
    ∃ (U : Mat (Space n)) (x : Space n → ℂ), BasisChange U ∧ dot x x=1 ∧
      ‖lag (run U x) (n+1)‖=a ∧
      triangle (run U x) (n+1) (n+1) = axis a + (radius (n+2) a : ℂ) * w ∧
      (w.im ≠ 0 → ∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m) ∧
      (w.im=0 → ∀ (I : Type) [Fintype I] (j : I → ℕ) (M : Operator (I → Space n)),
        ∃ W, BasisChange W ∧ chance M (run U x ∘ j) (run Uᴴ x ∘ j) W ≤ 1/2) := by
  obtain ⟨U,x,u,e,g,l,t⟩ := attain_circle n p.le q.le h
  have r : 0 < radius (n+2) a := by
    have : 0 < 1-a^2 := by nlinarith
    rw [radius]
    positivity
  have o : (triangle (run U x) (n+1) (n+1)).im = radius (n+2) a * w.im := by
    rw [t,Complex.add_im,center_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  refine ⟨U,x,u,e,?_,t,fun y => ?_,fun y I _ j M => ?_⟩
  · rw [l,Complex.norm_real,Real.norm_of_nonneg p.le]
  · apply (LastWindow.threshold u e (LateSign.size n) (by omega)).mpr
    change Witness (run U x) (n+1)
    exact ⟨g,by rw [o];exact mul_ne_zero r.ne' y⟩
  · exact never (LastWindow.forever (SignWindow.clock u e) (opposite u e) (mirror u e)
      (LateSign.size n).le g (by rw [o,y,mul_zero])) j M

theorem faint (n : ℕ) (p : 0 < ε) :
    ∃ (U : Mat (Space n)) (x : Space n → ℂ), BasisChange U ∧ dot x x=1 ∧
      (∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m) ∧
      |(triangle (run U x) (n+1) (n+1)).im| < ε ∧
      ∀ s, success (run U x) s (s+(n+1)) (s+2*(n+1)) < 1/2 + ε := by
  obtain ⟨h,b⟩ := ReturnTwist.balance
  have k : ReturnTwist.balanced^2 = 1/2 := by linarith
  let δ : ℝ := min ε 1/2
  have δ₀ : 0 < δ := by positivity
  have δ₁ : δ ≤ 1/2 := by
    have := min_le_right ε 1
    change min ε 1/2 ≤ 1/2
    linarith
  have δ₂ : δ < ε := by
    have := min_le_left ε 1
    change min ε 1/2 < ε
    linarith
  let w : ℂ := ⟨Real.sqrt (1-δ^2),δ⟩
  have c : Complex.normSq w=1 := by
    rw [Complex.normSq_apply]
    change Real.sqrt (1-δ^2) * Real.sqrt (1-δ^2) + δ*δ = 1
    rw [Real.mul_self_sqrt (by nlinarith)]
    ring
  have u := ReturnTwist.valid n b c
  have e := LateSign.ready n
  have r₀ : 0 ≤ radius (n+2) ReturnTwist.balanced := by
    rw [radius,k]
    positivity
  have r₁ : radius (n+2) ReturnTwist.balanced ≤ 1 := by
    have : ReturnTwist.balanced^(n+2) ≤ 1 := pow_le_one₀ h.le (by nlinarith)
    rw [radius,k]
    nlinarith [pow_nonneg h.le (n+2)]
  have o : |(triangle (run (ReturnTwist.twisted n ReturnTwist.balanced ReturnTwist.balanced w)
      (start n)) (n+1) (n+1)).im| < ε := by
    have v := ReturnTwist.signal n b c
    rw [ReturnTwist.path] at v
    rw [v]
    change |-radius (n+2) ReturnTwist.balanced * δ| < ε
    rw [neg_mul,abs_neg,abs_mul,abs_of_nonneg r₀,abs_of_pos δ₀]
    nlinarith
  refine ⟨_,_,u,e,(ReturnTwist.delayed n b h h c).mpr δ₀.ne',o,fun s => ?_⟩
  rw [success,center (SignWindow.clock u e),add_lt_add_iff_left]
  have y : 1 ≤ Real.sqrt 3 := by
    rw [Real.one_le_sqrt]
    norm_num
  exact lt_of_le_of_lt (div_le_self (abs_nonneg _) y) o

theorem unoriented (h : BasisChange U) (e : dot x x=1) (q : Witness (run U x) t) (i j k : ℕ) :
    success (run Uᴴ x) i j k = success (run U x) i j k ∧
      ¬LastForm.Equivalent U x Uᴴ x := by
  refine ⟨?_,LastForm.distinct q⟩
  rw [success,success,signal,signal,reflected (mirror h e),Complex.conj_im,abs_neg]

end ClockNetwork.LastSignal
end



/-!
The outcomes of the cyclic permutation on three ports are its eigenprojections. For an orbit and its mirror the trace identity holds for any complex parameter. At cube roots of unity it gives a sector probability test with the same success in every frame. The eigenvalue exp(2πi/3) serves a positive imaginary part and its conjugate a negative one.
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
open CycleProbe (Three cycle sector test omega)
open CycleMaximum (contest)

theorem sectors (u : Orbit f) (v : Orbit g) (r : Mirror f g) (i j k : ℕ) (z : ℂ)
    (h : BasisChange U) :
    contest (test X z) (inputs f i j k) (inputs g i j k) U =
      1/2 - 2/3 * z.im * (mark f i j k).im := by
  have o : ThreeSymmetry.Invariant (sector X z) := by
    intro M p
    have c : Commute M (cycle X) := ThreeSymmetry.rotating X M p
    unfold sector
    exact (((Commute.one_right M).add_right (c.smul_right _)).add_right
      ((c.mul_right c).smul_right _)).smul_right _
  have q (A : Mat (Three X)) :
      probability (test X z) (changeBasis (ThreeSymmetry.parallel U) A) =
        probability (test X z) A := by
    change (BinarySign.mat (BinarySign.op (sector X z)) *
      changeBasis (ThreeSymmetry.parallel U) A).trace.re =
        (BinarySign.mat (BinarySign.op (sector X z)) * A).trace.re
    rw [BinarySign.matrix,UnitaryAverage.unchanged o (ThreeSymmetry.actions X) ⟨U,h,rfl⟩]
  have a := CycleProbe.chance (LateSign.prepared u i) (LateSign.prepared u j)
    (LateSign.prepared u k) z
  have b := CycleProbe.chance (LateSign.prepared v i) (LateSign.prepared v j)
    (LateSign.prepared v k) z
  rw [CycleProbe.read,phase] at a b
  rw [reflected r] at b
  rw [contest,q,q,inputs,inputs,a,b,Complex.mul_re,Complex.mul_re,Complex.conj_re,
    Complex.conj_im]
  ring

theorem prescription (u : Orbit f) (v : Orbit g) (r : Mirror f g) (i j k : ℕ)
    (h : BasisChange U) :
    (∀ q, cycle X *ᵥ q = omega • q ↔ sector X (conj omega) *ᵥ q = q) ∧
    (∀ q, cycle X *ᵥ q = conj omega • q ↔ sector X omega *ᵥ q = q) ∧
    contest (test X (conj omega)) (inputs f i j k) (inputs g i j k) U =
      1/2 + (mark f i j k).im / Real.sqrt 3 ∧
    contest (test X omega) (inputs f i j k) (inputs g i j k) U =
      1/2 - (mark f i j k).im / Real.sqrt 3 := by
  have e : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have p : 0 < Real.sqrt 3 := by positivity
  have l (w : ℂ) (c : CycleProbe.Root w) (q : Three X → ℂ) :
      cycle X *ᵥ q = conj w • q ↔ sector X w *ᵥ q = q := by
    constructor
    · intro o
      rw [sector,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,
        Matrix.smul_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,o,Matrix.mulVec_smul,o,
        smul_smul w,c.1,smul_smul (conj w) (conj w) q,c.2,smul_smul (conj w) w,
        mul_comm (conj w) w,c.1]
      module
    · intro o
      rw [← o,Matrix.mulVec_mulVec,CycleProbe.eigen X c,Matrix.smul_mulVec]
  refine ⟨fun q => by simpa using l (conj omega) CycleProbe.other q,
    l omega CycleProbe.primitive,?_,?_⟩
  · rw [sectors u v r i j k _ h,Complex.conj_im,omega]
    field_simp
    linear_combination (2*(mark f i j k).im) * e
  · rw [sectors u v r i j k _ h,omega]
    field_simp
    linear_combination (-2*(mark f i j k).im) * e

end ClockNetwork.LastSignal
end



/-!
Two of the three outcome probabilities of the cyclic permutation already determine the complex closed product of three states.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open scoped ComplexConjugate Matrix
variable {Z : Type} [Fintype Z] {A B C D E F : Mat Z}

theorem determined (h : State A) (g : State B) (k : State C) (a : State D) (b : State E)
    (c : State F) (p : read 1 A B C = read 1 D E F)
    (q : read omega A B C = read omega D E F) : phase A B C = phase D E F := by
  rw [chance h g k,chance a b c] at p q
  simp only [one_mul,Complex.mul_re,omega] at p q
  have r : (phase A B C).re = (phase D E F).re := by linarith
  refine Complex.ext r ?_
  rw [r] at q
  have s : 0 < Real.sqrt 3 := by positivity
  have : Real.sqrt 3 * (phase A B C).im = Real.sqrt 3 * (phase D E F).im := by linarith
  exact mul_left_cancel₀ s.ne' this

end ClockNetwork.CycleProbe
end



/-!
The smallest case of the sharp signal. In dimension two the optimal return has squared modulus one half and the signal is one quarter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix

theorem two : stay 2^2 = 1/2 ∧ peak 2 = 1/4 := by
  have e : stay 2^2 = 1/2 := by
    rw [stay,Real.sq_sqrt (by positivity)]
    norm_num
  refine ⟨e,?_⟩
  rw [peak,e,leak,Real.sq_sqrt (by positivity)]
  norm_num

end ClockNetwork.LateSign
end



/-!
A balanced gate with a unit phase on its return column has signal proportional to the imaginary part of that phase. It attains the optimum in dimension two and reaches at most one sixteenth in dimension six.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

theorem gate (n : ℕ) (h : Complex.normSq w=1) :
    (triangle (run (phased n balanced w) (ket (high n))) (n+1) (n+1)).im =
      -(balanced^(n+4) * w.im) := by
  have k : Equivalent (twisted n balanced balanced w) (start n) (phased n balanced w)
      (ket (high n)) := ⟨_,_,identification n _ _⟩
  have e : balanced^2 = 1/2 := by linarith [balance.2]
  rw [← k.product]
  change (triangle (path n balanced balanced w) (n+1) (n+1)).im = _
  rw [signal n balance.2 h,LastSignal.radius,e,pow_add balanced (n+2) 2,e]
  ring

theorem two :
    |(triangle (run (phased 0 balanced Complex.I) (ket (high 0))) 1 1).im| = LateSign.peak 2 := by
  have e : balanced^2 = 1/2 := by linarith [balance.2]
  have h : (triangle (run (phased 0 balanced Complex.I) (ket (high 0))) 1 1).im =
      -(balanced^4 * Complex.I.im) := gate 0 (by simp)
  rw [h,LateSign.two.2,Complex.I_im,mul_one,abs_neg,show balanced^4 = (balanced^2)^2 by ring,e]
  norm_num

theorem six (h : Complex.normSq w=1) :
    |(triangle (run (phased 4 balanced w) (ket (high 4))) 5 5).im| = |w.im|/16 ∧
      |w.im|/16 ≤ 1/16 := by
  have e : balanced^2 = 1/2 := by linarith [balance.2]
  have k : (triangle (run (phased 4 balanced w) (ket (high 4))) 5 5).im =
      -(balanced^8 * w.im) := gate 4 h
  have y : |w.im| ≤ 1 := by
    rw [Complex.normSq_apply] at h
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [mul_self_nonneg w.re])
  refine ⟨?_,by linarith⟩
  rw [k,show balanced^8 = (balanced^2)^4 by ring,e,abs_neg,abs_mul]
  norm_num
  ring

end ClockNetwork.ReturnTwist
end



/-!
A step with real entries moves a real vector to real vectors. The earlier real example is of this kind, so every inner product between two of its dates is real.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

theorem real_run (h : ∀ i j, conj (U i j) = U i j) (g : ∀ i, conj (x i) = x i) (k : ℕ)
    (i : X) : conj (run U x k i) = run U x k i := by
  induction k generalizing i with
  | zero => rw [SignWindow.zero];exact g i
  | succ k o =>
    rw [SignWindow.next]
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,h,o]

theorem real_original (n : ℕ) (i j : Fin (n+2)) : conj (original n i j) = original n i j := by
  unfold original block back UnitaryAverage.relabel LateSign.gate LateSign.mode
  simp only [Matrix.mul_apply,map_sum,map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · split_ifs <;> simp [ket] <;> split_ifs <;> simp
  · split_ifs <;> simp

theorem real_overlaps (n s k : ℕ) :
    (dot (run (original n) (ket (high n)) s) (run (original n) (ket (high n)) k)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have h := real_run (real_original n) (x := ket (high n))
    (fun i => by unfold ket;split_ifs <;> simp)
  simp only [dot,map_sum,map_mul,h]

end ClockNetwork.ReturnTwist
end



/-!
A step in the reduced form with the optimal return and a final phase whose power is plus or minus the imaginary unit attains the largest three-date signal. For every clock with that signal the central triple, four distinct dates, four inputs with a repeat and the five-date list have exact values given by the dimension alone. The six-dimensional example with final phase exp(-iπ/10) is such a clock. Its closed products on the dates 0, 5 and 10 have imaginary parts 27/256 and -27/256.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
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
open LateSign (Space ket step start orbit extra)
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin 4 → ℕ}

theorem tuned (n : ℕ) (h : Complex.normSq z=1)
    (q : z^(n+1)=Complex.I ∨ z^(n+1)=-Complex.I) :
    BasisChange (step n (stay (n+2)) (leak (n+2)) z) ∧
      Top (step n (stay (n+2)) (leak (n+2)) z) (start n) n := by
  obtain ⟨p,_,e,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  refine ⟨LateSign.valid n e h,fun i a b => LateSign.quiet _ _ _ a (by omega),?_⟩
  have o : |(z^(n+1)).im| = 1 := by
    rcases q with q|q <;> rw [q] <;> simp
  change |(triangle (orbit n (stay (n+2)) (leak (n+2)) z) (n+1) (n+1)).im| = _
  rw [LateSign.signal n e,o,mul_one,abs_of_pos p,LateSign.peak]

theorem Top.triple (h : Top U x n) (u : BasisChange U) (e : dot x x=1) (s : ℕ) :
    CycleMaximum.Exact (LastSignal.inputs (run U x) s (s+(n+1)) (s+2*(n+1)))
      (LastSignal.inputs (run Uᴴ x) s (s+(n+1)) (s+2*(n+1))) (LastSignal.best (n+2)) := by
  have a := LastSignal.optimum (SignWindow.clock u e) (SignWindow.opposite u e) (mirror u e)
    s (s+(n+1)) (s+2*(n+1))
  rwa [LastSignal.success,LastSignal.center (SignWindow.clock u e),h.2] at a

theorem Top.dates (h : Top U x n) (u : BasisChange U) (e : dot x x=1)
    (k : Fintype.card X=n+2) (i : FourDates.Inside r s (n+1)) :
    ∃ v, SparseCycle.Best (run U x ∘ r) (run Uᴴ x ∘ r) v ∧ v ≤ LastSignal.best (n+2) ∧
      (v = LastSignal.best (n+2) ↔ FourDates.Covers r s (n+1)) := by
  have a := FourDates.clock u e k (by omega) (h.threshold u e k) i
  have o : FourDates.center (run U x) (n+1) = LastSignal.best (n+2) := by
    rw [FourDates.center,FourDates.radius,h.2,LastSignal.best]
  simp only [show n+2-1 = n+1 by omega] at a
  rw [o] at a
  exact ⟨_,a⟩

theorem Top.inputs (h : Top U x n) (u : BasisChange U) (e : dot x x=1)
    (k : Fintype.card X=n+2) (i : ∀ i, r i ∈ Set.Icc s (s+2*(n+1))) :
    ∃ v, SparseCycle.Best (run U x ∘ r) (run Uᴴ x ∘ r) v ∧ v ≤ RepeatDate.best (n+2) ∧
      (v = RepeatDate.best (n+2) ↔ RepeatDate.repeats r s (n+1)) := by
  have a := RepeatDate.logical u e k (by omega) (h.threshold u e k) (r:=r) (s:=s)
    (by simpa only [show n+2-1 = n+1 by omega] using i)
  have o : RepeatDate.high (run U x) (n+1) = RepeatDate.best (n+2) := by
    rw [RepeatDate.high,FourDates.radius,h.2,RepeatDate.best]
  simp only [show n+2-1 = n+1 by omega] at a
  rw [o] at a
  exact ⟨_,a.1.original,a.2.1,a.2.2.1⟩

theorem Top.five (h : Top U x n) (u : BasisChange U) (e : dot x x=1)
    (k : Fintype.card X=n+2) (p : 0 < j) (q : j < n+1) :
    ∃ M, Fits M ∧ ∀ V, BasisChange V →
      chance M (FiveDates.list (run U x) (n+1) j) (FiveDates.list (run Uᴴ x) (n+1) j) V =
        FiveDates.benchmark (n+2) := by
  obtain ⟨_,M,a,b⟩ := FiveDates.five (SignWindow.clock u e) (SignWindow.opposite u e)
    (mirror u e) k h.witness p q
  exact ⟨M,a,fun V v => by rw [b V v,FiveDates.benchmark_value u e k h]⟩

theorem six :
    have z := ToneRead.spin (-(Real.pi/10))
    have U := step 4 (stay 6) (leak 6) z
    stay 6 = Real.sqrt 3/2 ∧ leak 6 = 1/2 ∧ z^5 = -Complex.I ∧
      BasisChange U ∧ Top U (start 4) 4 ∧
      (triangle (run U (start 4)) 5 5).im = 27/256 ∧
      (triangle (run Uᴴ (start 4)) 5 5).im = -(27/256) := by
  intro z U
  have a : stay 6 = Real.sqrt 3/2 := by
    rw [stay,show ((6:ℕ):ℝ)/((6:ℕ)+2) = 3/2^2 by norm_num,Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have b : leak 6 = 1/2 := by
    rw [leak,show (2:ℝ)/((6:ℕ)+2) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have o : z^5 = -Complex.I := by
    change ToneRead.spin (-(Real.pi/10))^5 = _
    rw [ToneRead.power,show ((5:ℕ):ℝ) * -(Real.pi/10) = -(Real.pi/2) by push_cast;ring]
    apply Complex.ext
    · rw [(ToneRead.components _).1,Real.cos_neg,Real.cos_pi_div_two,Complex.neg_re,
        Complex.I_re,neg_zero]
    · rw [(ToneRead.components _).2,Real.sin_neg,Real.sin_pi_div_two,Complex.neg_im,
        Complex.I_im]
  have h : Complex.normSq z=1 := by
    change Complex.normSq (ToneRead.spin _) = 1
    rw [Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow]
  obtain ⟨u,v⟩ := tuned 4 h (Or.inr o)
  obtain ⟨_,_,e,_⟩ := LateSign.tuning (show 0 < 6 by omega)
  have d : LastSignal.radius (4+2) (stay 6) = 27/256 := by
    rw [LastSignal.radius,show 1-stay 6^2 = leak 6^2 by linarith,← LateSign.six]
    rfl
  have y : (triangle (run U (start 4)) 5 5).im = 27/256 := by
    change (triangle (orbit 4 (stay 6) (leak 6) z) (4+1) (4+1)).im = _
    rw [LastSignal.splitter 4 e,show (4:ℕ)+1 = 5 from rfl,o,d,Complex.add_im,
      LastSignal.center_im,show (-1:ℂ)^4 = 1 by norm_num,one_mul,map_neg,Complex.conj_I,
      neg_neg,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  refine ⟨a,b,o,u,v,y,?_⟩
  rw [reversed,Complex.conj_im,y]

theorem table :
    have U := step 4 (stay 6) (leak 6) (ToneRead.spin (-(Real.pi/10)))
    have f := run U (start 4)
    have g := run Uᴴ (start 4)
    CycleMaximum.Exact (LastSignal.inputs f 0 5 10) (LastSignal.inputs g 0 5 10)
        (LastSignal.best 6) ∧
      SparseCycle.Best (f ∘ ![0,1,5,10]) (g ∘ ![0,1,5,10]) (LastSignal.best 6) ∧
      SparseCycle.Best (f ∘ ![0,0,5,10]) (g ∘ ![0,0,5,10]) (RepeatDate.best 6) ∧
      ∃ M, Fits M ∧ ∀ V, BasisChange V →
        chance M (f ∘ ![0,5,10,1,6]) (g ∘ ![0,5,10,1,6]) V = FiveDates.benchmark 6 := by
  intro U f g
  obtain ⟨_,_,_,u,h,_⟩ := six
  have e := LateSign.ready 4
  have k := LateSign.size 4
  have a : FourDates.Inside ![0,1,5,10] 0 (4+1) := by
    refine ⟨fun i j q => ?_,fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd q (by decide)
    · fin_cases i <;> exact ⟨by decide,by decide⟩
  obtain ⟨v,b,_,c⟩ := h.dates u e k a
  rw [c.mpr ⟨⟨0,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩⟩] at b
  obtain ⟨w,o,_,y⟩ := h.inputs u e k (RepeatDate.inside 0 (4+1))
  rw [y.mpr (RepeatDate.realizes 0 (4+1))] at o
  exact ⟨h.triple u e 0,b,o,h.five u e k (show 0 < 1 by omega) (by omega)⟩

end ClockNetwork.LastForm
end



/-!
The encoded pure state is supported on equal labels, with the coefficients of the logical state in the eigenbasis of the step. Either marginal of the stationary source is therefore diagonal at every offset, with the squared moduli of those coefficients as weights.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}
open FrameShell (Iso Shell keepLeft keepRight send)

theorem encode (C : Model U) (x : X → ℂ) (p : X × X) :
    (embed C *ᵥ x) p = if p.1=p.2 then (C.Vᴴ *ᵥ x) p.1 else 0 := by
  simp only [Matrix.mulVec,dotProduct,embed]
  split
  · rfl
  · simp

theorem weights (C : Model U) (x : X → ℂ) :
    keepLeft (send (embed C) (ray x)) =
        Matrix.diagonal (fun i => (Complex.normSq ((C.Vᴴ *ᵥ x) i) : ℂ)) ∧
      keepRight (send (embed C) (ray x)) =
        Matrix.diagonal (fun i => (Complex.normSq ((C.Vᴴ *ᵥ x) i) : ℂ)) := by
  rw [ShellSign.projector]
  constructor
  · ext i j
    simp only [keepLeft,ray,Matrix.vecMulVec_apply,Pi.star_apply,encode,Matrix.diagonal_apply]
    by_cases q : i=j
    · subst q
      simp [Complex.normSq_eq_conj_mul_self,mul_comm]
    · simp only [if_neg q]
      apply Finset.sum_eq_zero
      intro y _
      by_cases a : i=y
      · subst a
        simp [Ne.symm q]
      · simp [a]
  · ext i j
    simp only [keepRight,ray,Matrix.vecMulVec_apply,Pi.star_apply,encode,Matrix.diagonal_apply]
    by_cases q : i=j
    · subst q
      simp [Complex.normSq_eq_conj_mul_self,mul_comm]
    · simp only [if_neg q]
      apply Finset.sum_eq_zero
      intro y _
      by_cases a : y=i
      · subst a
        simp [q]
      · simp [a]

theorem marginals (C : Model U) (e : dot x x=1) (t : ℝ) :
    keepLeft (source C (ray x) t) =
        Matrix.diagonal (fun i => (Complex.normSq ((C.Vᴴ *ᵥ x) i) : ℂ)) ∧
      keepRight (source C (ray x) t) =
        Matrix.diagonal (fun i => (Complex.normSq ((C.Vᴴ *ᵥ x) i) : ℂ)) := by
  have w : State (ray x) := ⟨ray_psd _,by rw [trace_ray,← Readout.dot_self,e]⟩
  have p := physical C w t
  exact ⟨p.2.2.1.trans (weights C x).1,p.2.2.2.trans (weights C x).2⟩

end ClockNetwork.UnitaryClock
end



/-!
An asymmetric centered law has a first nonzero odd moment. Its order lies between three and twice the dimension minus one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
open UnitaryClock (Model)

theorem order (C : Model U) (e : dot x x=1) (h : ¬Balanced C x) :
    ∃ k, First (weight C x) (center (weight C x) C.F) k ∧ 3 ≤ 2*k+1 ∧
      2*k+1 ≤ 2*Fintype.card X-1 := by
  obtain ⟨k,w⟩ := first.mp h
  have q := range w (centered C.F (normalized C e))
  exact ⟨k,w,by omega,by omega⟩

end ClockNetwork.OddLag
end



/-!
The score of a scaled triple of real dates is its exact optimal value at every scale. Its leading term at small scale is the first nonzero odd moment times an explicit polynomial in the two spacings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

theorem leading (e : dot x x=1) (w : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) k)
    (r : 0 < u) (s : 0 < v) :
    (∀ t, Optimal C x (dates (three u v) t) (score C x u v t)) ∧
      Tendsto (fun t : ℝ => (score C x u v t-1/2)/t^(2*k+1)) (𝓝[>] 0)
        (𝓝 (|OddLag.moment (OddLag.weight C x) (center (OddLag.weight C x) C.F) (2*k+1)| /
          ((2*k+1).factorial * Real.sqrt 3) * ((u+v)^(2*k+1) - (u^(2*k+1)+v^(2*k+1))))) := by
  refine ⟨fun t => physical C e u v t,?_⟩
  have h := limit e w r s
  rwa [gain,scale,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast,
    div_div] at h

end ClockNetwork.OddScore
end



/-!
A clock with the largest integer delay is asymmetric. Asymmetry therefore does not decide a prescribed list. On such a clock every selection from the dates before the delay fails, at every translate and real start, while short real triples succeed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {u v : ℝ} {d : ℕ}
open Filter Topology
open UnitaryClock (Model total)
variable {U : Mat X} {x : X → ℂ}
open OddLag (Balanced)
open ShellSign (Allowed Detectable outcome)

theorem delayed (h : BasisChange U) (e : dot x x=1) (C : Model U) (k : Fintype.card X=d)
    (p : 2 ≤ d) (q : LastWindow.Witness (SignWindow.run U x) (d-1)) : ¬Balanced C x := by
  have w := (LastWindow.shell h e C k p).mpr q
  exact (classification C e).mp ⟨_,_,_,(w _).mpr le_rfl⟩

theorem insufficient (d : ℕ) (p : 2 ≤ d) (r : 0 < u) (s : 0 < v) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ) (C : Model U),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧ ¬Balanced C x ∧
      (∀ (I : Type) [Fintype I] (j : I → ℕ), (∀ i, j i < 2*(d-1)) →
        ∀ (l : ℕ) (τ : ℝ) (M : Operator (I → X × X)), ∃ W, Allowed (total C) W ∧
          outcome C x (ShellSign.dates fun i => l+j i) (-ShellSign.dates fun i => l+j i) M τ W
            ≤ 1/2) ∧
      ∀ᶠ t in 𝓝[>] 0, Detectable C x (dates (three u v) t) (-dates (three u v) t) := by
  obtain ⟨X,_,U,x,C,k,h,e,q,_⟩ := LastSignal.attain d p
  have w := (LastWindow.threshold h e k p).mp q
  have a := delayed h e C k p w
  exact ⟨X,_,U,x,C,k,h,e,a,fun I _ j b l τ M => LastWindow.shell_early h e C k p w j b l τ M,
    sufficiently_small e a r s⟩

end ClockNetwork.OddPower
end



/-!
With at most two different real dates in a list of any length, every closed product is real, and every operator has an adverse energy-conserving frame at every real start.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
open UnitaryClock (Model total)
variable {U : Mat X} {x : X → ℂ} {d : I → ℝ}
open ShellSign (Allowed outcome)

theorem two_dates (C : Model U) (e : dot x x=1) (a b : ℝ) (l : ∀ i, d i=a ∨ d i=b) :
    (∀ p, (loopValue p (ShellSign.list C x d)).im = 0) ∧
      ∀ (t : ℝ) (M : Operator (I → X × X)), ∃ W, Allowed (total C) W ∧
        outcome C x d (-d) M t W ≤ 1/2 := by
  have h := two C e a b l
  refine ⟨fun p => ?_,fun t M => ShellSign.obstruction e h t M⟩
  have k : Mirror (ShellSign.list C x d) (ShellSign.list C x (-d)) := fun i j => by
    rw [OddLag.dates,OddLag.dates,Pi.neg_apply,Pi.neg_apply,neg_sub_neg,← neg_sub,
      OddLag.negative]
  rw [ShellSign.products C e] at h
  have y : loopValue p (ShellSign.list C x d) = loopValue p (ShellSign.list C x (-d)) :=
    not_not.mp fun y => h ⟨p,y⟩
  rw [reflected k] at y
  exact Complex.conj_eq_iff_im.mp y.symm

end ClockNetwork.OddPower
end



/-!
Every permutation of three ports is one rotation, its inverse or an involution.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle

theorem rotations : ∃ p : Equiv.Perm (Fin 3), p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 0 ∧ p ≠ p⁻¹ ∧
    p*p*p = 1 ∧ ∀ l : Equiv.Perm (Fin 3), l = p ∨ l = p⁻¹ ∨ l*l = 1 :=
  ⟨finRotate 3,by decide,by decide,by decide,by decide,by decide,by decide⟩

end ClockNetwork.SparseCycle
end



/-!
Counting inputs in the logical experiment with an unknown frame, repetitions allowed. A list of at most two ports never wins, and three ports are bounded by the three-date value for every effect. At full delay fewer than four inputs in the first informative window cannot exceed the best triple, and four is the least number with a strict improvement. Equality with the largest four-input value singles out the two optimal classes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SignWindow (run Direction)
open FourDates (center)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {n m d s : ℕ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin m → ℕ}

theorem logical_few (u : BasisChange U) (e : dot x x=1) (r : Fin m → ℕ) (h : m ≤ 2)
    (M : Operator (Fin m → X)) :
    ∃ V, BasisChange V ∧ chance M (run U x ∘ r) (run Uᴴ x ∘ r) V ≤ 1/2 := by
  apply blocked
  by_contra w
  have a : Normal (run U x ∘ r) := fun i => (SignWindow.clock u e).normal _
  have b : Normal (run Uᴴ x ∘ r) := fun i => (SignWindow.opposite u e).normal _
  have k : Mirror (run U x ∘ r) (run Uᴴ x ∘ r) := fun i j => SignWindow.mirror u e _ _
  obtain ⟨p,y⟩ := (sign a b k).mp ((criterion a b).mpr w)
  exact y (SparseCycle.real (DateLimit.involution p h) _)

theorem logical_three (u : BasisChange U) (e : dot x x=1) (r : Fin 3 → ℕ)
    {M : Operator (Fin 3 → X)} (k : Effect M) :
    ∃ V, BasisChange V ∧ chance M (run U x ∘ r) (run Uᴴ x ∘ r) V ≤
      LastSignal.success (run U x) (r 0) (r 1) (r 2) := by
  obtain ⟨p,p₀,p₁,p₂,a,b,c⟩ := SparseCycle.rotations
  have o : SparseCycle.Isolated (run U x ∘ r) p := by
    refine ⟨a,fun l h g => ?_⟩
    rcases c l with y|y|y
    · exact absurd y h
    · exact absurd y g
    · exact SparseCycle.real y _
  have f : Normal (run U x ∘ r) := fun i => (SignWindow.clock u e).normal _
  have g : Normal (run Uᴴ x ∘ r) := fun i => (SignWindow.opposite u e).normal _
  have h : Mirror (run U x ∘ r) (run Uᴴ x ∘ r) := fun i j => SignWindow.mirror u e _ _
  have w := (SparseCycle.third f g h o b).2 M k
  have y : loopValue p (run U x ∘ r) =
      conj (LastSignal.mark (run U x) (r 0) (r 1) (r 2)) := by
    rw [loopValue,Fin.prod_univ_three,p₀,p₁,p₂]
    simp only [LastSignal.mark,map_mul,dual,Function.comp_apply]
  rw [LastSignal.success,LastSignal.signal]
  rwa [SparseCycle.amplitude,y,Complex.conj_im,abs_neg] at w

theorem logical_short (u : BasisChange U) (e : dot x x=1) (d₀ : Fintype.card X=d)
    (p : 2 ≤ d) (q : ∀ m, Direction U x m ↔ 2*d-1 ≤ m)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*(d-1))) (l : m < 4) {M : Operator (Fin m → X)}
    (k : Effect M) :
    ∃ V, BasisChange V ∧ chance M (run U x ∘ r) (run Uᴴ x ∘ r) V ≤
      center (run U x) (d-1) := by
  rcases (by omega : m ≤ 2 ∨ m=3) with a|rfl
  · obtain ⟨V,v,w⟩ := logical_few u e r a M
    exact ⟨V,v,w.trans (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))⟩
  obtain ⟨V,v,w⟩ := logical_three u e r k
  refine ⟨V,v,w.trans ?_⟩
  have g := (LastWindow.threshold u e d₀ p).mp q
  rw [LastSignal.success,LastSignal.placement (SignWindow.clock u e) g.1 (by omega)
    (h 0) (h 1) (h 2)]
  split
  · exact le_rfl
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_nonneg _) (by positivity))

def Gains (U : Mat X) (x : X → ℂ) (t m : ℕ) : Prop :=
  ∃ (s : ℕ) (r : Fin m → ℕ), (∀ i, r i ∈ Set.Icc s (s+2*t)) ∧
    ∃ M : Operator (Fin m → X), Effect M ∧
      ∀ V, BasisChange V → center (run U x) t < chance M (run U x ∘ r) (run Uᴴ x ∘ r) V

theorem logical_minimum (u : BasisChange U) (e : dot x x=1) (d₀ : Fintype.card X=d)
    (p : 2 ≤ d) (q : ∀ m, Direction U x m ↔ 2*d-1 ≤ m) :
    IsLeast {m | Gains U x (d-1) m} 4 := by
  constructor
  · have a := logical u e d₀ p q (inside 0 (d-1))
    obtain ⟨M,k,y⟩ := a.1.original.1
    exact ⟨0,_,inside 0 (d-1),M,k.1,fun V v => by
      rw [y V v]
      exact a.2.2.2.mpr (realizes 0 (d-1))⟩
  rintro m ⟨s,r,h,M,k,y⟩
  by_contra l
  obtain ⟨V,v,w⟩ := logical_short u e d₀ p q h (by omega) k
  exact (y V v).not_ge w

theorem extremizers {r : Fin 4 → ℕ} (u : BasisChange U) (e : dot x x=1)
    (d₀ : Fintype.card X=n+2) (q : ∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*(n+1))) :
    forecast (run U x) r s (n+1) = best (n+2) ↔ repeats r s (n+1) ∧
      (LastForm.Equivalent (LastForm.representative n) (LateSign.start n) U x ∨
        LastForm.Equivalent (LastForm.representative n)ᴴ (LateSign.start n) U x) := by
  obtain ⟨C⟩ := UnitaryClock.realize u
  have a := (universal u e C d₀ (by omega) (fun m => (ShellSign.integer C e m).trans (q m))
    (r:=r) (s:=s) (by simpa only [show n+2-1 = n+1 by omega] using h)).2.2
  have w := (LastWindow.threshold u e d₀ (by omega)).mp q
  rw [show n+2-1 = n+1 by omega] at w
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock u e) d₀.le w.1
  have k : LastForm.Top U x n ↔ LastSignal.OptimalShape (run U x) (n+1) := by
    rw [LastForm.Top,LastSignal.observable c]
    exact ⟨fun z => z.2,fun z => ⟨w.1,z⟩⟩
  rw [← LastForm.two_classes u e d₀,k]
  simpa only [show n+2-1 = n+1 by omega] using a

end ClockNetwork.RepeatDate
end



/-!
Counting distinct dates in the logical experiment with an unknown frame. At full delay at most four distinct dates in the first informative window cannot exceed the best triple for any effect. Five is the least number with a strict improvement in dimension at least three, and no improvement fits in dimension two.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateLimit
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SignWindow (run Direction)
open FourDates (center)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {n m d s : ℕ}
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin m → ℕ}

theorem logical_bound (u : BasisChange U) (e : dot x x=1) (d₀ : Fintype.card X=d)
    (p : 2 ≤ d) (q : ∀ m, Direction U x m ↔ 2*d-1 ≤ m) (h : Schedule r s (d-1)) (l : m ≤ 4)
    {M : Operator (Fin m → X)} (k : Effect M) :
    ∃ V, BasisChange V ∧ chance M (run U x ∘ r) (run Uᴴ x ∘ r) V ≤
      center (run U x) (d-1) := by
  rcases (by omega : m < 4 ∨ m=4) with a|rfl
  · exact RepeatDate.logical_short u e d₀ p q h.2 a k
  have z := FourDates.clock u e d₀ p q (r:=r) (s:=s) h
  obtain ⟨V,v,w⟩ := z.1.2 M k
  exact ⟨V,v,w.trans z.2.1⟩

def Gains (U : Mat X) (x : X → ℂ) (t m : ℕ) : Prop :=
  ∃ (s : ℕ) (r : Fin m → ℕ), Schedule r s t ∧
    ∃ M : Operator (Fin m → X), Effect M ∧
      ∀ V, BasisChange V → center (run U x) t < chance M (run U x ∘ r) (run Uᴴ x ∘ r) V

theorem logical_minimum (u : BasisChange U) (e : dot x x=1) (d₀ : Fintype.card X=d)
    (p : 3 ≤ d) (q : ∀ m, Direction U x m ↔ 2*d-1 ≤ m) :
    IsLeast {m | Gains U x (d-1) m} 5 := by
  constructor
  · obtain ⟨⟨a,b⟩,_,M,k,y⟩ := FiveDates.clock u e d₀ p q (show 0 < 1 by omega)
      (show 1 < d-1 by omega)
    refine ⟨0,_,⟨a,fun i => ⟨Nat.zero_le _,by simpa only [zero_add] using b i⟩⟩,M,k.1,
      fun V v => ?_⟩
    have g := (LastWindow.threshold u e d₀ (by omega)).mp q
    obtain ⟨n,j⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-1 ≠ 0)
    rw [j] at g y ⊢
    obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock u e) (by omega) g.1
    change _ < chance M (FiveDates.list (run U x) (n+1) 1) (FiveDates.list (run Uᴴ x) (n+1) 1) V
    rw [y V v]
    exact FiveDates.better c g
  rintro m ⟨s,r,h,M,k,y⟩
  by_contra l
  obtain ⟨V,v,w⟩ := logical_bound u e d₀ (by omega) q h (by omega) k
  exact (y V v).not_ge w

theorem logical_possible (u : BasisChange U) (e : dot x x=1) (d₀ : Fintype.card X=d)
    (p : 2 ≤ d) (q : ∀ m, Direction U x m ↔ 2*d-1 ≤ m) :
    (∃ m, Gains U x (d-1) m) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨m,s,r,h,M,k,y⟩
    by_contra l
    have := capacity h
    obtain ⟨V,v,w⟩ := logical_bound u e d₀ p q h (by omega) k
    exact (y V v).not_ge w
  exact fun b => ⟨_,(logical_minimum u e d₀ b q).1⟩

end ClockNetwork.DateLimit
end



/-!
The five-date test depends only on inner products of the listed vectors, and these are unchanged by a common shift of all dates. For each translate a conserving test attains the five-date score in the logical experiment. In the stationary experiment each translate admits a test that works at every real start.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open ShellSign (outcome dates)
open UnitaryClock (Model)
open SignWindow (run Direction)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ} {j d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)

theorem shifted {f : ℕ → X → ℂ} {t : ℕ} (o : SignWindow.Orbit f) (g : LastWindow.Gap f t)
    (a : 0 < j) (b : j < t) (s : ℕ) :
    Sparse (fun i => f (s+plan t j i)) ∧
      signed (fun i => f (s+plan t j i)) = signed (list f t j) := by
  have h := sparse o g a b
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simpa only [o.shift] using h.a
  · simpa only [o.shift] using h.b
  · simpa only [o.shift] using h.c
  · simpa only [o.shift] using h.d
  simp only [signed,triangle,chain,o.shift,list,Function.comp_apply]

theorem translate (u : BasisChange U) (e : dot x x=1) (d₀ : Fintype.card X=d) (p : 3 ≤ d)
    (q : ∀ m, Direction U x m ↔ 2*d-1 ≤ m) (a : 0 < j) (b : j < d-1) (s : ℕ) :
    ∃ M, Fits M ∧ ∀ V, BasisChange V →
      chance M (fun i => run U x (s+plan (d-1) j i)) (fun i => run Uᴴ x (s+plan (d-1) j i)) V =
        score (run U x) (d-1) := by
  have g := (LastWindow.threshold u e d₀ (by omega)).mp q
  have o := SignWindow.clock u e
  obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-1 ≠ 0)
  rw [k] at g b ⊢
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model o (by omega) g.1
  obtain ⟨h,y⟩ := shifted o g.1 a b s
  obtain ⟨M,l,z⟩ := reader (fun _ => o.normal _)
    (s := fun i => run Uᴴ x (s+plan (n+1) j i))
    (fun _ => (SignWindow.opposite u e).normal _) (fun _ _ => SignWindow.mirror u e _ _) h
  exact ⟨M,l,fun V v => by rw [z V v,y,formula c a b]⟩

theorem shell_translate (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 3 ≤ d) (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (a : 0 < j) (b : j < d-1) (s : ℕ) :
    ∃ M, Fits M ∧ ∀ (τ : ℝ) (W : Mat (X × X)), BasisChange W →
      outcome C x (dates fun i => s+plan (d-1) j i) (-dates fun i => s+plan (d-1) j i) M τ W =
        score (run U x) (d-1) := by
  have g := (LastWindow.shell u e C d₀ (by omega)).mp q
  have o := SignWindow.clock u e
  obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-1 ≠ 0)
  rw [k] at g b ⊢
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model o (by omega) g.1
  obtain ⟨h,y⟩ := shifted o g.1 a b s
  obtain ⟨M,l,z⟩ := encoded (UnitaryClock.encoded C) (fun _ => o.normal _)
    (s := fun i => run Uᴴ x (s+plan (n+1) j i))
    (fun _ => (SignWindow.opposite u e).normal _) (fun _ _ => SignWindow.mirror u e _ _) h
  refine ⟨M,l,fun τ W v => ?_⟩
  rw [ShellSign.actual,ShellSign.positive,ShellSign.negative,ShellSign.score,
    ← formula c a b,← y]
  exact z _ (UnitaryAverage.compose v (UnitaryClock.shift _ τ))

end ClockNetwork.FiveDates
end
