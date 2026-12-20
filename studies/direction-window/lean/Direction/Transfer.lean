import Direction.Scoring

-- ClockLastSignalPhysical.lean

/-!
Sharp minimax values on independent stationary pairs at any three integer offsets from a common real origin.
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

def calendar (i j k : ℕ) : Fin 3 → ℕ := ![i,j,k]

theorem physical (C : UnitaryClock.Model U) (e : dot x x=1) (i j k : ℕ) :
    OddScore.Optimal C x (ShellSign.dates (calendar i j k))
      (success (SignWindow.run U x) i j k) := by
  have m := OddScore.optimum C e (ShellSign.dates (calendar i j k))
  rw [ShellSign.positive,← OddScore.phase] at m
  let f := SignWindow.run U x
  change OddScore.Optimal C x _ (OddScore.points
    (CycleProbe.phase (ray (f i)) (ray (f j)) (ray (f k)))) at m
  rw [phase] at m
  exact m

theorem shell_bound (h : BasisChange U) (e : dot x x=1) (C : UnitaryClock.Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (a : i ∈ Set.Icc s (s+2*(d-1))) (b : j ∈ Set.Icc s (s+2*(d-1)))
    (c : k ∈ Set.Icc s (s+2*(d-1))) :
    let f := SignWindow.run U x
    OddScore.Optimal C x (ShellSign.dates (calendar i j k)) (success f i j k) ∧
    (1/2 < success f i j k ↔ Covers s (d-1) i j k) ∧
    success f i j k ≤ best d ∧ (success f i j k = best d ↔
      Covers s (d-1) i j k ∧ OptimalShape f (d-1)) := by
  have r := (LastWindow.shell h e C d₀ p).mp q
  have u := SignWindow.clock h e
  have y := scores u r.1 (by omega) (by omega) a b c
  rw [show d-1+1 = d by omega] at y
  exact ⟨physical C e i j k, useful u r (by omega) a b c,y⟩

end ClockNetwork.LastSignal
end

-- ClockLastSignalAttain.lean

/-!
One explicit extremizer for every dimension, with a date-independent physical measurement on the three specified ports. Six-dimensional benchmark.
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

open LateSign (step turn start orbit)

theorem example_score (n : ℕ) (s : ℕ) :
    let d := n+2
    let t := n+1
    success (orbit n (stay d) (leak d) (turn n)) s (s+t) (s+2*t) = best d := by
  obtain ⟨p,_,h,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  dsimp only
  rw [success,center (LateSign.source n h (LateSign.turn_unit n)),LateSign.strength n h p]
  rfl

theorem attain (d : ℕ) (p : 2 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ) (C : UnitaryClock.Model U),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      (∀ m, Direction U x m ↔ 2*d-1 ≤ m) ∧
      (∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) ∧
      ∀ s, let i := s
           let j := s+(d-1)
           let k := s+2*(d-1)
           CycleMaximum.Exact (inputs (SignWindow.run U x) i j k)
             (inputs (SignWindow.run Uᴴ x) i j k) (best d) ∧
           OddScore.Optimal C x (ShellSign.dates (calendar i j k)) (best d) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le p
  rw [show d=n+2 by omega]
  obtain ⟨_,_,h,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  have u := LateSign.valid n h (LateSign.turn_unit n)
  obtain ⟨C⟩ := UnitaryClock.realize u
  have e := LateSign.ready n
  have y := (LateSign.attain n).1
  refine ⟨_,_,_,_,C,LateSign.size n,u,e,y,fun m => ?_,fun s => ?_⟩
  · rw [ShellSign.integer C e]
    exact y m
  dsimp only
  rw [← example_score n s]
  exact ⟨optimum (SignWindow.clock u e) (opposite u e) (mirror u e) _ _ _,
    physical C e _ _ _⟩

theorem six : best 6 = 1/2 + 9 * Real.sqrt 3 / 256 ∧
    0.56089241120 < best 6 ∧ best 6 < 0.56089241121 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h : best 6 = 1/2 + 9 * Real.sqrt 3 / 256 := by
    rw [best,LateSign.six,add_right_inj]
    field_simp
    nlinarith
  rw [h]
  have p : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  refine ⟨rfl,?_,?_⟩
  · nlinarith
  · nlinarith

end ClockNetwork.LastSignal
end

-- ClockLastSignalLimit.lean

/-!
Asymptotic advantage and explicit finite-dimension logarithmic error by squeezing the optimized return probability.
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

open Filter Topology

theorem logarithm (p : 0 < d) :
    -1 ≤ (d:ℝ)*Real.log (stay d) ∧
    (d:ℝ)*Real.log (stay d) ≤ -1 + 2/((d:ℝ)+2) := by
  have r : 0 < (d:ℝ) := by positivity
  have s : 0 < (d:ℝ)/(d+2) := by positivity
  rw [LateSign.stay,Real.log_sqrt s.le]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos s)
        (show (0:ℝ) ≤ 2 by norm_num)) r.le)
    field_simp
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos s)
        (show (0:ℝ) ≤ 2 by norm_num)) r.le) (le_of_eq ?_)
    field_simp
    ring

theorem vanishing :
    Tendsto (fun d : ℕ => 2/((d:ℝ)+2)) atTop (𝓝 0) := by
  exact (tendsto_const_nhds (x:=(2:ℝ))).div_atTop
    (tendsto_atTop_mono (fun d : ℕ => le_add_of_nonneg_right (show (0:ℝ) ≤ 2 by norm_num))
      tendsto_natCast_atTop_atTop)

theorem survival :
    Tendsto (fun d : ℕ => stay d ^ d) atTop (𝓝 (Real.exp 1)⁻¹) := by
  have h : Tendsto (fun d : ℕ => (d:ℝ)*Real.log (stay d)) atTop (𝓝 (-1)) := by
    have g := (tendsto_const_nhds (x:=(-1:ℝ))).add vanishing
    rw [add_zero] at g
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
      ((eventually_gt_atTop 0).mono fun _ p => (logarithm p).1)
      ((eventually_gt_atTop 0).mono fun _ p => (logarithm p).2)
  rw [← Real.exp_neg]
  refine h.rexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d p
  rw [Real.exp_nat_mul,Real.exp_log (LateSign.tuning p).1]

theorem scaled_peak :
    Tendsto (fun d : ℕ => (d:ℝ)*LateSign.peak d) atTop (𝓝 (2/Real.exp 1)) := by
  have h := ((tendsto_const_nhds (x:=(2:ℝ))).sub
    (vanishing.const_mul 2)).mul survival
  rw [mul_zero,sub_zero,← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards with d
  rw [LateSign.peak,leak,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem asymptotic :
    Tendsto (fun d : ℕ => (d:ℝ)*(best d-1/2)) atTop (𝓝 (2/(Real.exp 1 * Real.sqrt 3))) := by
  have h := scaled_peak.div_const (Real.sqrt 3)
  rw [div_div] at h
  refine h.congr' ?_
  filter_upwards with d
  rw [best]
  ring

end ClockNetwork.LastSignal
end

-- ClockLastSignalStability.lean

/-!
Conditional stability within the early-zero class. A small relative loss in the triangle forces both the return modulus and the accumulated phase near their optimal values.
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

theorem excess (c : Coordinates f n w a b z) :
    let d := n+2
    let S := |(triangle f (n+1) (n+1)).im|
    S + S * (a-stay d)^2 ≤ LateSign.peak d := by
  dsimp only
  have l := c.nonneg
  rcases l.eq_or_lt with u | p
  · rw [c.signal,← u,zero_pow (by omega : n+2 ≠ 0)]
    simpa using (positive (show 0 < n+2 by omega)).le
  have e := (LateSign.tuning (show 0 < n+2 by omega)).1
  have h : |(triangle f (n+1) (n+1)).im| ≤
      (a+2*stay (n+2))*a^(n+2-1) := by
    refine (envelope c).trans ?_
    rw [show n+2-1=n+1 by omega,pow_succ' a (n+1),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_pos p 3]) (by positivity)
  refine le_trans (add_le_add (envelope c) ?_) (remainder (by omega) a p)
  rw [penalty,mul_comm _ ((a-stay (n+2))^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem stability (c : Coordinates f n w a b z) {δ : ℝ} (e : δ ≤ 1)
    (p : (1-δ) * LateSign.peak (n+2) ≤ |(triangle f (n+1) (n+1)).im|) :
    let d := n+2
    (1-δ)*(a-stay d)^2 ≤ δ ∧ 1-δ ≤ |(z^(n+1)).im| ∧
      ((triangle f (n+1) (n+1)).re-a^4)^2 ≤ (2*δ-δ^2) * LateSign.peak d ^ 2 := by
  dsimp only
  have h := positive (show 0 < n+2 by omega)
  have k := LateSign.bound (show 0 < n+2 by omega) a c.nonneg
  refine ⟨?_,?_,?_⟩
  · have r := excess c
    dsimp only at r
    apply (mul_le_mul_iff_left₀ h).mp
    linarith [mul_le_mul_of_nonneg_right p (sq_nonneg (a-stay (n+2)))]
  · rw [c.signal,← show 1-a^2=b^2 by linarith [c.law.norm]] at p
    apply (mul_le_mul_iff_left₀ h).mp
    rw [mul_comm |(z^(n+1)).im|]
    exact p.trans (mul_le_mul_of_nonneg_right k (abs_nonneg _))
  let y := triangle f (n+1) (n+1) - axis a
  have l : ‖y‖ ≤ LateSign.peak (n+2) := (circle c).le.trans k
  have b₀ := pow_le_pow_left₀ (norm_nonneg y) l 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at b₀
  simp only [y,Complex.sub_re,Complex.sub_im,center_re,center_im,sub_zero] at b₀
  have v := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr e) h.le) p 2
  rw [sq_abs] at v
  linarith

end ClockNetwork.LastSignal
end
