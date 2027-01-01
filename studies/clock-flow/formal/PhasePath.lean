import ClockFlow.PhaseMetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A nonasymptotic bound, useful also for a single qubit laboratory.
No random choice of phases is needed in the conclusion. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open Cube Static Real Finset
open scoped ComplexConjugate
variable {I S : Type*}

def turn (P : Panel I) (θ : I → ℝ) (u v : Cell I) :=
  P u v * phase (weight θ u.1 u.2 v.1 v.2)

def angle (x : Signs I) (i : I) :=
  (if x (i,false) then π else 0) + (if x (i,true) then π/2 else 0)

theorem angle_z (x : Signs I) (i : I) : phase (angle x i) = z x i := by
  have g : phase (π/2) = Complex.I := by simp [phase]
  have p : phase π = -1 := Complex.exp_pi_mul_I
  have m (a b : ℝ) : phase (a+b) = phase a * phase b := by
    simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  unfold angle z
  rw [m]
  split_ifs <;> simp [p,g,show phase 0 = 1 by simp [phase]]

theorem turn_z (P : Panel I) (x : Signs I) : turn P (angle x) = rotate x P := by
  have g (a b : ℝ) : phase (a-b) = phase a * conj (phase b) := by
    simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      ← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  funext u v
  simp only [turn,rotate,factor,char,weight,
    show ∀ a b c d : ℝ, a-b-c+d=(a-b)-(c-d) by intros; ring,g,angle_z]

variable [Fintype I]

def vec (P : Panel I) : EuclideanSpace ℂ (Cell I × Cell I) :=
  WithLp.toLp 2 (fun a => P a.1 a.2)

def gap (P Q : Panel I) := √(gapSq P Q)

theorem gap_norm (P Q : Panel I) : gap P Q = ‖vec P - vec Q‖ / √2 := by
  rw [gap,gapSq,sqrt_div (by positivity),EuclideanSpace.norm_eq]
  conv_rhs => rw [Fintype.sum_prod_type]
  rfl

theorem reverse_triangle (P Q R : Panel I) : |gap P Q - gap R Q| ≤ gap P R := by
  rw [gap_norm,gap_norm,gap_norm,← sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  have g := abs_norm_sub_norm_le (vec P - vec Q) (vec R - vec Q)
  rw [sub_sub_sub_cancel_right] at g
  exact g

variable [DecidableEq I] {P : Panel I}

theorem large (hp : Spread P) : ∃ x, 1/2 ≤ gap (rotate x P) P := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ (score P P) univ_nonempty
  have lo (l : List (I × Bool)) (f : Signs I → ℝ) (h : ∀ y, score P P x ≤ f y) :
      ∀ y, score P P x ≤ smooth l f y := by
    induction l generalizing f with
    | nil => exact h
    | cons i l ih =>
      apply ih (mix i f)
      intro y
      unfold mix
      linarith [h y,h (Cube.flip i y)]
  let L := (univ : Finset (I × Bool)).toList
  have a := (lo L (score P P) (fun y => hx y (mem_univ _)) x).trans (mean hp hp L (by simp [L]) x)
  refine ⟨x,?_⟩
  rw [gap,distance hp hp]
  exact (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

theorem sweep (hp : Spread P) (d : ℝ) (h : 0 ≤ d) (b : d ≤ 1/2) :
    ∃ θ, gap (turn P θ) P = d := by
  obtain ⟨x,w⟩ := large hp
  let f (t : ℝ) := gap (turn P (fun i => t * angle x i)) P
  have c : Continuous f := by
    unfold f gap gapSq turn phase weight
    fun_prop
  have z : f 0 = 0 := by simp [f,gap,gapSq,turn,weight,phase]
  have k : f 1 = gap (rotate x P) P := by simp [f,turn_z]
  have e : d ∈ Set.Icc (f 0) (f 1) := by rw [z,k]; exact ⟨h,b.trans w⟩
  obtain ⟨t,_,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) c.continuousOn e
  exact ⟨_,eq⟩

theorem cover_path [Fintype S] (hp : Spread P) (R : S → Panel I) {ε : ℝ}
    (cover : ∀ θ, ∃ s, gap (turn P θ) (R s) ≤ ε) :
    1 ≤ 4*Fintype.card S*ε := by
  let m := Fintype.card S
  obtain ⟨s,_⟩ := cover (fun _ => 0)
  have h : (0:ℝ) < m := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s⟩
  have each (j : Fin (m+1)) : ∃ s, |j.val/(2*(m:ℝ)) - gap (R s) P| ≤ ε := by
    have r : (j.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    obtain ⟨θ,w⟩ := sweep hp (j.val/(2*(m:ℝ))) (by positivity)
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    obtain ⟨i,t⟩ := cover θ
    exact ⟨i, by rw [← w]; exact (reverse_triangle _ _ _).trans t⟩
  choose a p using each
  obtain ⟨i,j,d,e⟩ := Fintype.exists_ne_map_eq_of_card_lt a
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self m)
  have u := abs_le.mp (p i)
  have v := abs_le.mp (p j)
  rw [e] at u
  field_simp at u v
  change 1 ≤ 4*(m:ℝ)*ε
  rcases lt_or_gt_of_ne d with l|l
  · have r : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt l
    linarith
  · have r : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt l
    linarith

end ClockFlow.PhaseOrbit
