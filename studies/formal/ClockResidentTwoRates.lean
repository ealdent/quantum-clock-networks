import Formal.ClockResidentTwoSigns

/-! With equal positive amplitudes, agreement and disagreement account
for all of the interference in each of the two specified models. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Side
open Finset
variable {m : ℕ} [NeZero m] {A : RecordRule (2*m)} {f : Point (2*m) → ℂ}

def Complete (A : RecordRule (2*m)) :=
  ∀ e u, aligned A e u ∨ aligned (dressed A) e u

theorem original : Complete (plain (n := 2*m)) :=
  fun _ _ => Or.inl (faithful _ _ _)

theorem substituted : Complete (rival (n := 2*m)) := by
  intro e u
  rw [complementary]
  exact em _

theorem sum_signs (ha : TestBlank A) (hf : Supported A f) (h : Complete A) :
    signal f + signal (f ∘ C) =
      q * ∑ e, ∑ u, cross (amp A f e u false) (amp A f e u true) := by
  rw [measured ha hf,measured (dark ha) (rotated hf),← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [rotated_amp,rotated_amp]
  cases h e u with
  | inl t => simp [t,disjoint e u t]
  | inr t => simp [t,show ¬aligned A e u from fun a => disjoint e u a t]

theorem norm_control (f : Point (2*m) → ℂ) : Law.mass (f ∘ C) = Law.mass f :=
  Equiv.sum_comp C (fun z => Complex.normSq (f z))

theorem saturated (ha : Dark A) (h : Complete A) :
    rate (ray A 1) + rate (ray A 1 ∘ C) = (2+q)/2 := by
  have t : signal (ray A 1) + signal (ray A 1 ∘ C) = q * Law.mass (ray A 1) := by
    rw [sum_signs (at_sites ha) (on_support _ _) h,equal_weight]
    congr 1
    simp [constant_amp,cross,Edge]
    ring
  have p := (positive_weight A).ne'
  rw [born_rate _ p,born_rate _ (by rw [norm_control]; exact p),norm_control]
  field_simp
  linarith

theorem plain_plus :
    rate (ray (plain (n := 2*m)) 1 ∘ C) = 1/2 := by
  linarith [saturated (A := plain (n := 2*m)) plain_dark original,honest_rate (m := m)]

theorem rival_plus :
    rate (ray (rival (n := 2*m)) 1 ∘ C) = (1 + q*(2*m-1)/(4*m))/2 := by
  have h := saturated (A := rival (n := 2*m)) (wired_dark _) substituted
  rw [rival_rate] at h
  have e : q * (2*m+1)/(4*m) + q * (2*m-1)/(4*m) = q := by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
    ring
  linarith

theorem archive_plus (z : Point (2*m)) : rate (basis z ∘ C) = 1/2 := by
  have e : basis z ∘ C = basis (C.symm z) := by
    funext w
    simp only [basis,Function.comp_apply,C.apply_eq_iff_eq_symm_apply]
  rw [e,archive_rate]

theorem six_plus :
    let p := rate (ray (rival (n := 2*3)) 1 ∘ C)
    0.64731 < p ∧ p < 0.64732 := by
  dsimp only
  rw [rival_plus]
  have v : 0.707106 < q ∧ q < 0.707107 := by constructor <;> nlinarith [q_pos,q_sq]
  norm_num
  constructor <;> linarith

end ClockNetwork.Resident.Ring.Side
