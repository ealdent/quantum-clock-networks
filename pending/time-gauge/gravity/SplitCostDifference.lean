import SplitCostBase

/-! # A centered difference raises the power of the side length by one -/
noncomputable section
namespace ADM.Split.Cost
open TorusSpace SplitLimit SplitADM Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {κ : Type} {p : Form κ} {d w r t : ℕ}

theorem difference_scale (a : Radius) (n : ℕ) :
    (2*a.h n)⁻¹ ≤ (4*Real.pi)⁻¹ * ((n+1:ℕ):ℝ) := by
  have ha : (1:ℝ) ≤ a.steps n := by exact_mod_cast Nat.succ_le_of_lt (a.pos n)
  calc
    _ = (4*Real.pi)⁻¹ * ((n+1:ℕ):ℝ) / (a.steps n:ℝ) := by
      rw [Radius.h,mesh]
      field_simp
      ring
    _ ≤ _ := div_le_self (by positivity) ha

theorem mass_diff (a : Radius) (i : Axis) (n : ℕ) (s : Site n) (p : Form κ) :
    mass (expand n (.step (.diff i a) p) s) =
    (2*a.h n)⁻¹ * (mass (expand n p (s + rot n (arm i a n))) +
      mass (expand n p (s + rot n (-arm i a n)))) := by
  have hh := a.h_pos n
  simp only [expand,spread,Bool.false_eq_true,if_false,mass_scale,mass_plus,
    abs_neg,abs_one,one_mul,abs_of_pos (show 0 < (2*a.h n)⁻¹ by positivity)]

theorem Estimate.diff (hp : Estimate p d w r) (a : Radius) (i : Axis)
    (ha : ∀ n, a.steps n ≤ t) : Estimate (.step (.diff i a) p) d (w+1) (t+r) := by
  constructor
  · obtain ⟨C,hC,h⟩ := hp.growth
    refine ⟨(4*Real.pi)⁻¹ * (C+C),by positivity,fun n s => ?_⟩
    rw [mass_diff]
    refine (mul_le_mul (difference_scale a n) (add_le_add (h n _) (h n _))
      (add_nonneg (mass_nonneg _) (mass_nonneg _)) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring
  · intro n s
    rw [expand,spread,←max_self d]
    exact ((hp.degree n _).plus ((hp.degree n _).scale _)).scale _
  intro n s
  have h (y : Site n) (hy : RingAt (a.steps n) s y) :
      Fits y (fun l => ∀ b ∈ l, Within (t+r) s b.1) p :=
    (hp.support n y).mono fun _ hl b hb => ((Within.of_ring hy).mono (ha n)).add (hl b hb)
  exact Fits.step a i (h _ (arm_ring a i s).1) (h _ (arm_ring a i s).2)

theorem sym {L : E → E} {b : Bool} (h : ∀ s, Estimate (L (.field (s,b))) 1 w r)
    (i j : I) : Estimate (symField L b i j) 1 w r :=
  ((h (i,j)).add (h (j,i))).half_left

theorem pos (i j : I) : Estimate (q i j) 1 0 2 :=
  sym (fun _ => Estimate.field _ _) i j

theorem mom (i j : I) : Estimate (SplitADM.p i j) 1 0 2 :=
  sym (fun _ => Estimate.field _ _) i j

theorem deriv (a : Radius) (ha : ∀ n, a.steps n ≤ 2) (k i j : I) :
    Estimate (dq a k i j) 1 1 2 :=
  sym (fun _ => (Estimate.field _ 0).diff a k ha) i j

theorem second (a b i j : I) : Estimate (ddq a b i j) 1 2 2 :=
  sym (fun _ => ((Estimate.field _ 0).diff r1 b (t:=1) (fun _ => le_rfl)).diff r1 a (t:=1)
    (fun _ => le_rfl)) i j

#print axioms difference_scale
#print axioms mass_diff
#print axioms Estimate.diff
#print axioms sym
#print axioms pos
#print axioms mom
#print axioms deriv
#print axioms second
end ADM.Split.Cost
