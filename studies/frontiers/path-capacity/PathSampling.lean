import Frontiers.path_capacity.extensions.PathJoin

/-! Put a track on the compact unit interval. All equally spaced
sampling dates have their prescribed states, even at zero budget. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section
variable {n d : ℕ}

def time (n : ℕ) (x : Interval) : ℝ := n * x.val
def dates (n : ℕ) (i : Fin (n+1)) : Interval :=
  ⟨i.val / (n:ℝ),div_nonneg (by positivity) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (by positivity)⟩

theorem ordered (n : ℕ) : StrictMono (dates n) := by
  intro i j h
  have a : 0 < n := by omega
  exact div_lt_div_of_pos_right (show (i.val:ℝ) < j.val by exact_mod_cast h)
    (show (0:ℝ) < n by exact_mod_cast a)

theorem at_date (i : Fin (n+1)) : time n (dates n i) = (i.val:ℝ) := by
  by_cases z : n = 0
  · simp [time,z,show i.val = 0 by omega]
  exact mul_div_cancel₀ _ (by exact_mod_cast z : (n:ℝ) ≠ 0)

variable {R : Ensemble (n+1) (Fin d)} (T : Track R)

def Track.source : Source Interval d where
  state x := T.f (time n x)
  ps _ := T.ps _
  tr _ := T.tr _
  regular := T.c.comp (show Continuous (time n) by unfold time; fun_prop)

theorem Track.exact : T.source.sample (dates n) = R := by
  have h : T.source.state ∘ dates n = R.state := by
    funext i
    change T.f (time n (dates n i)) = _
    rw [at_date,T.nodes]
  cases R
  simp only [Source.sample,h]

theorem Track.limit : T.source.budget (PathCode.cost R) := by
  intro m t ht
  let u := fun i => time n (t i)
  let v := T.s ∘ u
  have g := (Fin.sum_univ_castSucc v).symm.trans (Fin.sum_univ_succ v)
  have a (i) : 0 ≤ u i := mul_nonneg (by positivity) (t i).property.1
  have b (i) : u i ≤ n := mul_le_of_le_one_right (by positivity) (t i).property.2
  have mono : Monotone u := fun i j h => mul_le_mul_of_nonneg_left
    (show (t i).val ≤ (t j).val from ht.monotone h) (by positivity)
  have nonneg (x y : ℝ) (l : 0 ≤ x) (q : x ≤ y) (r : y ≤ n) : T.s x ≤ T.s y :=
    sub_nonneg.mp ((arccos_nonneg _).trans (T.control x y l q r))
  have left : 0 ≤ v 0 := T.zero.ge.trans (nonneg _ _ le_rfl (a _) (b _))
  have right : v (Fin.last m) ≤ PathCode.cost R :=
    (nonneg _ _ (a _) (b _) le_rfl).trans_eq T.last
  calc
    PathCode.cost (T.source.sample t) ≤ ∑ i : Fin m, (v i.succ - v i.castSucc) :=
      sum_le_sum fun i _ => T.control _ _ (a _) (mono (Fin.castSucc_lt_succ i).le) (b _)
    _ ≤ PathCode.cost R := by rw [Finset.sum_sub_distrib]; linarith

theorem realize [NeZero d] (P : Ensemble (n+1) (Fin d)) :
    ∃ A : Source Interval d, A.sample (dates n) = P ∧ A.budget (PathCode.cost P) ∧
      ∀ L, A.budget L ↔ PathCode.cost P ≤ L := by
  let W := (follow P).some
  refine ⟨W.source,W.exact,W.limit,fun L => ⟨?_,?_⟩⟩
  · intro b
    have h := b n (dates n) (ordered n)
    rwa [W.exact] at h
  exact fun h m t k => (W.limit m t k).trans h

end
end PathMoments
