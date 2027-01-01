import SplitThreeWitness

/-! # Stability of the obstruction under corrections of low metric trace degree -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}

theorem part_add (k : ℕ) (X Y : End) : part k (X + Y) = part k X + part k Y := by
  have h : (Repeat.act shiftTrace)^[k] (X + Y) =
      (Repeat.act shiftTrace)^[k] X + (Repeat.act shiftTrace)^[k] Y := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',ih,map_add]
  rw [part,h,smul_add,part,part]

theorem same_above {a k : ℕ} {P : End} (h : part a P = 0) (hk : a ≤ k) (X : End) :
    part k (X + P) = part k X := by rw [part_add,part_zero h hk,add_zero]

/-- No bound on the magnitude, locality or cutoff dependence of the corrections. -/
theorem invariant {X Y Z P Q S : End}
    (hx : part 9 X = 0) (hy : part 9 Y = 0) (hz : part 9 Z = 0)
    (hp : part 7 P = 0) (hq : part 6 Q = 0) (hs : part 6 S = 0)
    (h : part 16 (Repeat.act Y Z) = 0) :
    part 22 (Repeat.act (X + P) (Repeat.act (Y + Q) (Z + S))) =
      part 22 (Repeat.act X (Repeat.act Y Z)) := by
  have x := (same_above hp (show 7 ≤ 9 by decide) X).trans hx
  have y := (same_above hq (show 6 ≤ 9 by decide) Y).trans hy
  have z := (same_above hs (show 6 ≤ 9 by decide) Z).trans hz
  have u : part 16 (Repeat.act (Y + Q) (Z + S)) = 0 := by
    rw [sixteen y z,same_above hq (by decide),same_above hs (by decide),←sixteen hy hz,h]
  rw [twenty_two x u,twenty_two hx h,fourteen y z,fourteen hy hz,fifteen y z,
    fifteen hy hz,same_above hp (by decide),same_above hp (by decide),
    same_above hq (by decide),same_above hs (by decide),same_above hs (by decide),
    same_above hq (by decide),same_above hq (by decide),same_above hs (by decide)]

def corrected (P Q S : ℕ → End) (j : ℕ) : End :=
  Repeat.act (W.action (normal c) j + P j)
    (Repeat.act (W.action (normal 1) j + Q j) (W.action (normal c) j + S j))

attribute [local irreducible] W.action normal Repeat.act part vacuum
theorem corrected_amplified {P Q S : ℕ → End} (hp : ∀ j, part 7 (P j) = 0)
    (hq : ∀ j, part 6 (Q j) = 0) (hs : ∀ j, part 6 (S j) = 0) :
    Amplified (corrected P Q S) := by
  apply amplified
  intro j
  have u := pair_sixteen j
  unfold innerPair at u
  have e := invariant (nine j c) (nine j 1) (nine j c) (hp j) (hq j) (hs j) u
  have t := normal_coefficient j
  unfold threeNormal innerPair at t
  refine undivided (X:=corrected P Q S j) (b:= -(scale j:ℂ)) ?_
  rw [corrected,e]
  exact t

attribute [local semireducible] part
theorem scalar_part (z : ℂ) (n : ℕ) : part (n+1) (z • (1:End)) = 0 := by
  rw [part,Function.iterate_succ_apply,map_smul,act_right,smul_zero]
  have hz : (Repeat.act shiftTrace)^[n] 0 = 0 :=
    Function.iterate_fixed (map_zero _) n
  rw [hz,smul_zero]

#print axioms part_add
#print axioms same_above
#print axioms invariant
#print axioms corrected_amplified
#print axioms scalar_part

end ADM.Split.Three
