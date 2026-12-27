import Formal.ClockInterveneTable
import Formal.ClockInterveneExchange

/-! A single excited stationary packet, with the same energy-preserving
controls, attains the lower bound over the entire family of experiments. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillLimit OrderLink OrderModel OrderEcho
open Complex

/-- (|00⟩ - |11⟩)/√2 in the two encoded labels. -/
def tied : Labels := fun a b => if a = b then halfRoot * StillGround.sign a else 0

theorem half_norm : normSq halfRoot = 1/2 := by
  rw [halfRoot,normSq_ofReal,← pow_two,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem tied_weights (a b : Bool) :
    normSq (tied a b) = if a = b then 1/2 else 0 := by
  unfold tied
  split <;> simp [map_mul,half_norm,signs]

theorem tied_size : size tied = 1 := by
  unfold size
  simp_rw [tied_weights]
  norm_num

theorem tied_eigen (i j : Bool) :
    device (trial i j tied) = trial i j tied := by
  rw [trial,drive_commutes,encoded_law]
  have h : smallH tied = tied := by
    funext a b
    cases a <;> cases b <;> simp [smallH,tied,StillGround.sign]
  rw [h]

theorem tied_stationary (i j : Bool) :
    Stationary (dm (trial i j tied)) ∧ normalized (dm (trial i j tied)) := by
  refine ⟨eigen_stationary (E := 1) ?_, dm_trace (trial_size tied_size i j)⟩
  intro x
  rw [tied_eigen, ofReal_one, one_mul]

theorem mixture (r s : ℝ) (i j y z : Bool) (ev : Event) :
    StillLimit.mass (table tied r s) i j y z ev =
      (StillLimit.mass (target r s) i j y z ev + StillLimit.mass (target r s) (!i) (!j) y z ev)/2 := by
  rw [event_weights]
  cases i <;> cases j <;> simp [push, tied_weights] <;> ring

theorem opposite (v r s : ℝ) (i j z : Bool) :
    StillLimit.mass (probability v r s) (!i) (!j) false z (ask i j) = 0 := by
  cases i <;> cases j <;> simp [StillLimit.mass,ask,probability,route,firstLab,secondLab,effect,sign]

theorem tied_half (r s : ℝ) (i j z : Bool) :
    StillLimit.mass (table tied r s) i j false z (ask i j) = 1/2 := by
  rw [mixture,target,target_hit,opposite,add_zero]

theorem range_zero {v r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ v*s)
    (ht' : v*s ≤ 1) (y z : Bool) (ev : Event) :
    0 ≤ StillLimit.mass (probability v r s) false false y z ev := by
  have h := (OrderLink.valid hr hr' ht ht').ns
  have one (b c : Bool) :
      0 ≤ probability v r s false false y z b c (ev b c) := by
    have a : probability v r s false false y z b c (ev b c) =
        if ev b c (false,false) then (game v r s).h y z b c else 0 := by
      change _ = if ev b c (false,false) then
        probability v r s false false y z b c (fun _ => true) else 0
      rw [reproduce]
      cases e : ev b c (false,false) <;> simp [simulator,e]
    rw [a]
    split
    · exact h.nonneg ..
    · exact le_rfl
  exact add_nonneg (add_nonneg (add_nonneg (one _ _) (one _ _)) (one _ _)) (one _ _)

theorem target_nonneg {v r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ht : 0 ≤ v*s) (ht' : v*s ≤ 1) (i j y z : Bool) (ev : Event) :
    0 ≤ StillLimit.mass (probability v r s) i j y z ev := by
  by_cases h : i = false ∧ j = false
  · obtain ⟨rfl,rfl⟩ := h
    exact range_zero hr hr' ht ht' y z ev
  rw [reproduce, decompose]
  simp only [if_neg h]
  have g := ns hr (le_refl 0) (by linarith)
  exact div_nonneg (add_nonneg (row_range (g _) _ _ _).1
    (row_range (g _) _ _ _).1) (by norm_num)

theorem target_range {v r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ht : 0 ≤ v*s) (ht' : v*s ≤ 1) (i j y z : Bool) (ev : Event) :
    0 ≤ StillLimit.mass (probability v r s) i j y z ev ∧ StillLimit.mass (probability v r s) i j y z ev ≤ 1 := by
  refine ⟨target_nonneg hr hr' ht ht' i j y z ev, ?_⟩
  have a := target_nonneg hr hr' ht ht' i j y z (fun b c x => !(ev b c x))
  rw [reproduce] at a ⊢
  linarith only [a, complement_mass r (v*s) i j y z ev]

/-- For every analyzer in the stated range, the whole table is within
one half for every setting and event. Equality already holds in each arm
of the fresh parity test. -/
theorem sharp_table {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Within (table tied r s) (target r s) (1/2) ∧
    ∀ i j z, StillLimit.mass (target r s) i j false z (ask i j) -
      StillLimit.mass (table tied r s) i j false z (ask i j) = 1/2 := by
  constructor
  · intro i j y z ev
    rw [mixture, target, abs_le]
    have a := target_range (v := 3/4) (s := s) hr hr' (by linarith) (by linarith)
    constructor <;> linarith only [a i j y z ev, a (!i) (!j) y z ev]
  intro i j z
  rw [target,target_hit,tied_half]
  norm_num

end ClockNetwork.Intervene.Relay
