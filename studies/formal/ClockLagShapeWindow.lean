import Formal.ClockLagShapeSeven
import Formal.ClockLotListProfile

/-!
The seven-step obstruction fits inside an explicit angular window. It controls the required number of ports and the signal power for a continuum of possible spacings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagShape
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial
variable {d : I → Fin 3} {P : ℝ[X]}
open LagPower (Short curve score Guarantee)
variable {U : Set ℝ}

theorem half_sine (s : Short t) : 4/9*t ≤ Real.sin (t/2) := by
  let a := t/2/(π/4)
  have h : (0:ℝ) < π/4 := by positivity
  have i : 0 ≤ a := div_nonneg (by linarith [s.1]) h.le
  have j : a ≤ 1 := (div_le_one h).mpr (by linarith [s.2])
  have v : 8/9*(π/4) ≤ Real.sin (π/4) := by
    rw [Real.sin_pi_div_four]
    have g : 1.4 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith [Real.pi_lt_d2]
  have z := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,Real.pi_pos.le⟩
    ⟨h.le,show π/4 ≤ π by linarith [Real.pi_pos]⟩ (sub_nonneg.mpr j) i (sub_add_cancel _ _)
  have e : a * (π/4) = t/2 := div_mul_cancel₀ _ h.ne'
  simp only [smul_eq_mul,Real.sin_zero,mul_zero,zero_add,e] at z
  apply le_trans _ z
  have u := mul_le_mul_of_nonneg_left v i
  linear_combination u - 8/9 * e

theorem inside (s : Short t) (b : u ∈ Set.Icc (1/64:ℝ) 1) :
    step t u ∈ Set.Icc (t/9) t := by
  obtain ⟨j,h,e⟩ := point s (show u ∈ Set.Ioc (0:ℝ) 1 from ⟨by linarith [b.1],b.2⟩)
  refine ⟨?_,h⟩
  have f (x : ℝ) : PortRead.gain x = 2 * Real.sin (x/2)^2 := by
    rw [PortRead.gain,Real.sin_sq_eq_half_sub,show 2*(x/2)=x by ring]
    ring
  have a := mul_le_mul_of_nonneg_left b.1 (PortRead.gains s.openStep).1.le
  rw [← e,f,f] at a
  have v := Real.sin_le (show 0 ≤ step t u / 2 by linarith [j.1])
  have c := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ step t u / 2 by linarith [j.1])
    (by linarith [j.2,Real.pi_pos])
  apply (sq_le_sq₀ (by linarith [s.1]) j.1.le).mp
  have x := pow_le_pow_left₀ (by linarith [s.1]) (half_sine s) 2
  have y := pow_le_pow_left₀ c v 2
  linarith only [a,x,y]

theorem subwindow (s : Short t) (h : b ∈ Set.Ioc (0:ℝ) (1/9)) :
    steps (Set.range ratio) t ⊆ Set.Icc (b*t) t := by
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  have z := inside s (admissible j)
  exact ⟨le_trans (mul_le_mul_of_nonneg_right h.2 s.1.le) (by linarith [z.1]),z.2⟩

theorem window_cost (s : Short t) (h : b ∈ Set.Ioc (0:ℝ) (1/9)) :
    (LotFrame.Reads quartet (Set.Icc (b*t) t) n ↔ 15 ≤ n) ∧
    (LotFrame.Physical quartet (Set.Icc (b*t) t) n ↔ 15 ≤ n) := by
  have low (r : LotFrame.Reads quartet (Set.Icc (b*t) t) n) : 15 ≤ n := by
    have q := LotList.restrict r (subwindow s h)
    rw [schedule] at q
    exact (LotFrame.seven (varied s) n).1.mp q
  have high (a : 15 ≤ n) : LotFrame.Physical quartet (Set.Icc (b*t) t) n := by
    obtain ⟨G,c,w,z⟩ := LotFrame.one ((BlindCost.quartet n).2.mpr a)
    refine ⟨G,c,w,fun p r u y => z p r u ?_⟩
    exact ⟨(mul_pos h.1 s.1).trans_le y.1,y.2.trans_lt s.openStep.2⟩
  exact ⟨⟨low,fun a => LotFrame.forget (high a)⟩,⟨fun r => low (LotFrame.forget r),high⟩⟩

theorem window (h : b ∈ Set.Ioc (0:ℝ) (1/9)) (a : 15 ≤ n) :
    LagPower.SharpRate quartet (fun t => Set.Icc (b*t) t) n 15 := by
  have d : Ordered [1/10,4/5,3/10,3/5] := by
    norm_num [Ordered,PortCut.Active,PortCut.minor,min_def,List.pairwise_cons]
  have j : changes (1/10) [4/5,3/10,3/5] = 3 := by norm_num [PortCut.changes,PortCut.side]
  obtain ⟨_,_,C,w,z⟩ := seven a
  obtain ⟨c,g,q,e,v,y⟩ := LagPower.hidden_ticket d
  rw [j] at e
  rw [j] at y
  refine ⟨c*b^15,mul_pos g (pow_pos h.1 _),C,w,fun t s => ⟨?_,?_⟩⟩
  · refine ⟨q,fun _ => ?_,v,fun u r => ?_⟩
    · change BlindStep.width q.plan ≤ n
      rw [e,BlindStep.cost]
      exact a
    have i := mul_pos h.1 s.1
    apply (y u ⟨i.trans_le r.1,r.2.trans s.2⟩).lower
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.le r.1 _) g.le
  intro G r
  obtain ⟨p,i,u,m,l⟩ := (z t s).2 G r
  exact ⟨p,i,u,subwindow s h m,l⟩

end ClockNetwork.LagShape
