import SplitFlatPairRead

/-! # The exact mixed response of two separated perturbations -/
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
open Cost (Nearby)

def response (s : Cell n) (u : Cell n → ℝ) := read (perturb u) s (normal 1)

private theorem response_eq {s : Cell n} {u v : Cell n → ℝ}
    (h : ∀ z, Nearby s z → u z = v z) : response s u = response s v := by
  simp only [response,normal,read_mul,read_add,field_kinetic,zero_add]
  apply congrArg
  have he (w : Cell n → ℝ) :
      read (perturb w) s potential = (expand n potential s).eval (perturb w) :=
    (eval_expand _ _ _).symm
  rw [he,he,Block.eval,Block.eval]
  apply sum_congr rfl
  intro i hi
  by_cases hz : (expand n potential s).c i = 0
  · rw [hz,zero_mul,zero_mul]
  have hl := Cost.potential_local s i hi hz
  apply congrArg
  unfold mono
  apply congrArg List.prod
  refine List.map_congr_left fun a ha => ?_
  simp only [perturb,h _ (hl a ha)]

private theorem difference_add (u v : Cell n → ℝ) (r : Radius) (i : I) :
    difference r i (u+v) = difference r i u + difference r i v := by
  funext z
  simp only [difference,Pi.add_apply]
  ring

private theorem difference_smul (u : Cell n → ℝ) (c : ℝ) (r : Radius) (i : I) :
    difference r i (c • u) = c • difference r i u := by
  funext z
  simp only [difference,Pi.smul_apply,smul_eq_mul]
  ring

private theorem difference_zero (r : Radius) (i : I) :
    difference (n:=n) r i 0 = 0 := by funext z; simp [difference]

def cross (s : Cell n) (u v : Cell n → ℝ) :=
  response s (u+v) - response s u - response s v + response s 0

def gradientCross (s : Cell n) (u v : Cell n → ℝ) :=
  gradient u s r1 0 * gradient v s r2 0 + gradient v s r1 0 * gradient u s r2 0

private theorem cross_flat (s : Cell n) (u v : Cell n → ℝ) (hu : u s = 0) (hv : v s = 0) :
    cross s u v = -(3/2:ℝ) * gradientCross s u v := by
  have huv : (u+v) s = 0 := by rw [Pi.add_apply,hu,hv,add_zero]
  unfold cross response
  rw [normal_flat _ _ huv,normal_flat _ _ hu,normal_flat _ _ hv,normal_flat _ _ rfl]
  simp only [gradientCross,gradient,second,difference_add,difference_zero,Pi.add_apply,Pi.zero_apply]
  ring

private theorem cross_away (s : Cell n) (u v : Cell n → ℝ)
    (hv : ∀ z, Nearby s z → v z = 0) :
    cross s u v = -(3/2:ℝ) * gradientCross s u v := by
  have he : response s (u+v) = response s u := response_eq fun z hz => by
    rw [Pi.add_apply,hv z hz,add_zero]
  have h₁ (r : Radius) (hr : r.steps n ≤ 2) : gradient v s r 0 = 0 := by
    have h := arm_ring r 0 s
    rw [gradient,difference,hv _ ((Cost.Within.of_ring h.1).mono hr),
      hv _ ((Cost.Within.of_ring h.2).mono hr),sub_zero,mul_zero]
  rw [cross,he,response_eq (v:=0) hv,gradientCross,
    h₁ r1 (by exact Nat.le_succ 1),h₁ r2 (by exact le_rfl)]
  ring

private theorem cross_swap (s : Cell n) (u v : Cell n → ℝ) :
    cross s u v = cross s v u := by
  rw [cross,cross,add_comm u v]
  abel

/-- At an endpoint the other pulse is outside the entire stencil. At
all other sites the central metric stays flat for both amplitudes. -/
theorem cross_pulses (s x y : Cell n) (h : ¬Nearby x y) (a b : ℝ) :
    cross s (a • spike x) (b • spike y) =
      -(3/2:ℝ) * a * b * gradientCross s (spike x) (spike y) := by
  have h₀ : cross s (a • spike x) (b • spike y) =
      -(3/2:ℝ) * gradientCross s (a • spike x) (b • spike y) := by
    by_cases hs : s = x
    · subst s
      apply cross_away
      intro z hz
      have hz' : z ≠ y := fun e => h (e ▸ hz)
      simp [spike,hz']
    by_cases ht : s = y
    · subst s
      rw [cross_swap,gradientCross,add_comm,←gradientCross]
      apply cross_away
      intro z hz
      have hz' : z ≠ x := fun e => h ((e ▸ hz : Nearby y x).symm)
      simp [spike,hz']
    exact cross_flat _ _ _ (by simp [spike,hs]) (by simp [spike,ht])
  rw [h₀]
  simp only [gradientCross,gradient,difference_smul,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms response
#print axioms cross
#print axioms gradientCross
#print axioms cross_pulses
end ADM.Split.FlatPair
