import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Global existence for a homogeneous equation with a uniform
Lipschitz bound on each finite time interval. Picard's radius may
grow with the initial datum, keeping the step size independent of it. -/
namespace SizeIVP
open Set Filter Metric Topology
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : ℝ → E → E} {a b c : ℝ} {K : ℝ≥0}

def works (F : ℝ → E → E) (a b : ℝ) (y : ℝ → E) :=
  ∀ t ∈ Icc a b, HasDerivWithinAt y (F t (y t)) (Icc a b) t

def join (b : ℝ) (y z : ℝ → E) (t : ℝ) := if t ≤ b then y t else z t

theorem pasted {y z : ℝ → E} (ab : a ≤ b) (bc : b ≤ c)
    (h : works F a b y) (g : works F b c z) (m : z b = y b) :
    works F a c (join b y z) := by
  have l (t : ℝ) (ht : t ∈ Icc a b) : join b y z t = y t := if_pos ht.2
  have r (t : ℝ) (ht : t ∈ Icc b c) : join b y z t = z t := by
    rcases ht.1.eq_or_lt with e|e
    · subst t;simp [join,m]
    · exact if_neg (not_le.mpr e)
  have u : works F a b (join b y z) := by
    intro t ht
    rw [l t ht]
    exact (h t ht).congr_of_mem l ht
  have v : works F b c (join b y z) := by
    intro t ht
    rw [r t ht]
    exact (g t ht).congr_of_mem r ht
  intro t ht
  rcases lt_trichotomy t b with x|x|x
  · apply (u t ⟨ht.1,x.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds x)] with i p q
    exact ⟨p.1,le_of_lt q⟩
  · subst t
    rw [← Icc_union_Icc_eq_Icc ab bc]
    exact (u b ⟨ab,le_rfl⟩).union (v b ⟨le_rfl,bc⟩)
  · apply (v t ⟨x.le,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds x)] with i p q
    exact ⟨le_of_lt q,p.2⟩

variable [CompleteSpace E]

theorem local_step (ab : a ≤ b) (d : 2 * (K:ℝ) * (b-a) ≤ 1)
    (lip : ∀ t ∈ Icc a b, LipschitzWith K (F t))
    (ct : ∀ x, ContinuousOn (fun t => F t x) (Icc a b))
    (zero : ∀ t ∈ Icc a b, F t 0 = 0) (x : E) :
    ∃ y, y a = x ∧ works F a b y := by
  let t : Icc a b := ⟨a,le_rfl,ab⟩
  have pic : IsPicardLindelof F t x ‖x‖₊ 0 (2*K*‖x‖₊) K := by
    refine ⟨fun s hs => (lip s hs).lipschitzOnWith, fun z _ => ct z, ?_, ?_⟩
    · intro s hs z hz
      have y := (lip s hs).norm_sub_le z 0
      rw [zero s hs,sub_zero,sub_zero] at y
      have basis : ‖z‖ ≤ ‖x‖ + ‖x‖ :=
        (norm_le_norm_sub_add z x).trans (add_le_add
          (by simpa only [mem_closedBall,dist_eq_norm] using hz) le_rfl)
      refine y.trans ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left basis K.coe_nonneg]
    · change _ * max (b-a) (a-a) ≤ _
      rw [sub_self,max_eq_left (sub_nonneg.mpr ab)]
      push_cast
      linarith [mul_le_mul_of_nonneg_right d (norm_nonneg x)]
  exact pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem interval (ab : a ≤ b)
    (lip : ∀ t ∈ Icc a b, LipschitzWith K (F t))
    (ct : ∀ x, ContinuousOn (fun t => F t x) (Icc a b))
    (zero : ∀ t ∈ Icc a b, F t 0 = 0) (x : E) :
    ∃ y, y a = x ∧ works F a b y := by
  obtain ⟨n,big⟩ := exists_nat_gt (2*(K:ℝ)*(b-a))
  have gap := sub_nonneg.mpr ab
  have pos : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) big
  let d := (b-a) / n
  have nn : 0 ≤ d := by unfold d;positivity
  have sm : 2*(K:ℝ)*d ≤ 1 := by
    rw [show d = (b-a)/n from rfl,← mul_div_assoc,div_le_one pos]
    exact big.le
  let endAt (m : ℕ) := a + m*d
  have last : endAt n = b := by
    unfold endAt d
    rw [mul_div_cancel₀ _ pos.ne']
    ring
  have ends (m : ℕ) (h : m ≤ n) : endAt m ≤ b := by
    rw [← last]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) nn)
  have before (m : ℕ) : a ≤ endAt m := le_add_of_nonneg_right (by positivity)
  have sol (m : ℕ) (h : m ≤ n) : ∃ y, y a = x ∧ works F a (endAt m) y := by
    induction m with
    | zero =>
      have sub : Icc a (endAt 0) ⊆ Icc a b := Icc_subset_Icc le_rfl (ends 0 h)
      apply local_step (K:=K) (before 0) _ (fun s hs => lip s (sub hs))
        (fun z => (ct z).mono sub) (fun s hs => zero s (sub hs))
      simp [endAt]
    | succ m ih =>
      obtain ⟨y,ini,u⟩ := ih (Nat.le_of_succ_le h)
      have sub : Icc (endAt m) (endAt (m+1)) ⊆ Icc a b :=
        Icc_subset_Icc (before m) (ends _ h)
      have step : endAt (m+1) - endAt m = d := by unfold endAt;push_cast;ring
      have le := sub_nonneg.mp (step.symm ▸ nn : 0 ≤ endAt (m+1)-endAt m)
      obtain ⟨z,e,v⟩ := local_step (K:=K) le (by rw [step];exact sm)
        (fun s hs => lip s (sub hs)) (fun z => (ct z).mono sub)
        (fun s hs => zero s (sub hs)) (y (endAt m))
      exact ⟨join (endAt m) y z,by rw [join,if_pos (before m),ini],pasted (before m) le u v e⟩
  simpa only [last] using sol n le_rfl

end
end SizeIVP
