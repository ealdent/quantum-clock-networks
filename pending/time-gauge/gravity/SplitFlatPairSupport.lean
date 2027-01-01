import SplitFlatPairLocal

/-! # The two intermediate sites of a three-step separation -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

/-- Signed axial displacement in mesh steps, reduced periodically. -/
def walk (x : Cell n) (i : ℤ) := x + rot n (fun j => if j = 0 then i else 0)

theorem walk_walk (x : Cell n) (i j : ℤ) : walk (walk x i) j = walk x (i+j) := by
  funext k
  by_cases h : k = 0 <;> simp [walk,rot,h,add_assoc]

private theorem walk_small (hn : 20 ≤ n) (x : Cell n) (i j : ℤ)
    (h : -20 ≤ i-j ∧ i-j ≤ 20) : walk x i = walk x j ↔ i = j := by
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  have he := congrFun (add_left_cancel (a:=x) e) 0
  simp only [rot,↓reduceIte] at he
  exact mod_small hn he h.1 h.2

theorem jump_separated (hn : 20 ≤ n) (x : Cell n) : ¬ Cost.Nearby x (jump x) := by
  intro h
  obtain ⟨k,hk,hl,he⟩ := h 0
  have eq : (↑(3:ℤ) : ZMod (n+1)) = k := add_left_cancel (a:=x 0) he
  have := mod_small hn eq (by omega) (by omega)
  omega

private theorem spike_walk (x s : Cell n) (i : ℤ) :
    spike x (walk s i) = spike (walk x (-i)) s := by
  have hw (z : Cell n) : walk z 0 = z := by funext k; simp [walk,rot]
  have he : walk s i = x ↔ s = walk x (-i) := by
    constructor
    · intro h
      rw [←h,walk_walk,add_neg_cancel,hw]
    intro h
    rw [h,walk_walk,neg_add_cancel,hw]
  simp only [spike,he]

private theorem gradient_spike (x s : Cell n) (r : Radius) :
    gradient (spike x) s r 0 = (2*r.h n)⁻¹ *
      (spike (walk x (-(r.steps n:ℤ))) s - spike (walk x (r.steps n:ℤ)) s) := by
  have h : s + rot n (arm 0 r n) = walk s (r.steps n:ℤ) := by
    funext k
    by_cases hk : k = 0 <;> simp [walk,arm,rot,hk,Ne.symm]
  have k : s + rot n (-arm 0 r n) = walk s (-(r.steps n:ℤ)) := by
    funext a
    by_cases ha : a = 0 <;> simp [walk,arm,rot,ha,Ne.symm]
  rw [gradient,difference,h,k,spike_walk,spike_walk,neg_neg]

private theorem spike_mul (x y s : Cell n) :
    spike x s * spike y s = if x = y then spike x s else 0 := by
  by_cases h : s = x
  · subst s
    simp [spike]
  simp [spike,h]

private theorem impulse_pair (hn : 20 ≤ n) (x s : Cell n) :
    (spike (walk x (-1)) s - spike (walk x 1) s) *
      (spike (walk x 1) s - spike (walk x 5) s) +
    (spike (walk x 2) s - spike (walk x 4) s) *
      (spike (walk x (-2)) s - spike (walk x 2) s) =
    -(spike (walk x 1) s + spike (walk x 2) s) := by
  simp +decide (disch := decide) [sub_mul,mul_sub,spike_mul,walk_small hn]
  ring

theorem gradient_cross_jump (hn : 20 ≤ n) (x s : Cell n) :
    gradientCross s (spike x) (spike (jump x)) =
      -(1 / (8 * mesh n ^ 2)) * (spike (walk x 1) s + spike (walk x 2) s) := by
  have h₁ : r1.h n = mesh n := by simp [r1,Radius.h,Radius.fixed]
  have h₂ : r2.h n = mesh n * 2 := by simp [r2,Radius.h,Radius.fixed]
  rw [show jump x = walk x 3 from rfl]
  simp only [gradientCross,gradient_spike,walk_walk,h₁,h₂,
    show r1.steps n = 1 from rfl,show r2.steps n = 2 from rfl,
    Nat.cast_one,Nat.cast_ofNat,show (3:ℤ)+ -2 = 1 by decide,show (3:ℤ)+2 = 5 by decide,
    show (3:ℤ)+ -1 = 2 by decide,show (3:ℤ)+1 = 4 by decide]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (2 * mesh n)⁻¹ _ (2 * (mesh n * 2))⁻¹,
    ←mul_add,impulse_pair hn]
  have hp := mesh_pos n
  field_simp
  ring

#print axioms walk
#print axioms walk_walk
#print axioms jump_separated
#print axioms gradient_cross_jump
end ADM.Split.FlatPair
