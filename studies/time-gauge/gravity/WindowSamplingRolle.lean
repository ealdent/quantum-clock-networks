import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Interpolation at finitely many real zeros

Rolle's theorem is applied to an ordered set of nodes. No lower bound on
the distance between nodes is needed.
-/
noncomputable section
open Filter
open scoped ContDiff Topology
namespace WindowSampling

private theorem rolle_chain {B : ℝ} (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (s : Fin (n+1) → ℝ) (hs : StrictMono s) (hB : ∀ i, |s i| ≤ B)
    (hz : ∀ i, g (s i) = 0) :
    ∃ y : ℝ, |y| ≤ B ∧ iteratedDeriv n g y = 0 := by
  induction n generalizing g with
  | zero => exact ⟨s 0,hB 0,by rw [iteratedDeriv_zero,hz]⟩
  | succ n ih =>
    have h (i : Fin (n+1)) :
        ∃ y ∈ Set.Ioo (s i.castSucc) (s i.succ), deriv g y = 0 :=
      exists_deriv_eq_zero (hs i.castSucc_lt_succ) hg.continuous.continuousOn
        ((hz _).trans (hz _).symm)
    choose u hu hd using h
    have mono : StrictMono u := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := hij
      exact (hu i).2.trans_le ((hs.monotone hle).trans (hu j).1.le)
    have bd (i : Fin (n+1)) : |u i| ≤ B :=
      abs_le.mpr ⟨(abs_le.mp (hB i.castSucc)).1.trans (hu i).1.le,
        (hu i).2.le.trans (abs_le.mp (hB i.succ)).2⟩
    rw [iteratedDeriv_succ']
    exact ih (contDiff_infty_iff_deriv.mp hg).2 u mono bd hd

private theorem diff_linear {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (fun t => (t-a)*f t) =
      fun t => (t-a)*iteratedDeriv (n+1) f t + ((n:ℝ)+1)*iteratedDeriv n f t := by
  have d (k : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)) x).hasDerivAt
  induction n with
  | zero =>
    funext x
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    have hd := (((hasDerivAt_id' x).sub_const a).mul (d 0 x)).deriv
    simpa only [iteratedDeriv_zero,Nat.cast_zero,zero_add,one_mul,add_comm] using hd
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ,ih]
    have hd := ((((hasDerivAt_id' x).sub_const a).mul (d (n+1) x)).add
      ((d n x).const_mul ((n:ℝ)+1))).deriv
    refine hd.trans ?_
    rw [Nat.cast_succ]
    ring

private def nodes (S : Finset ℝ) (x : ℝ) := ∏ a ∈ S, (x-a)

private theorem monic_nodes (S : Finset ℝ) :
    ContDiff ℝ ∞ (nodes S) ∧
      iteratedDeriv S.card (nodes S) = fun _ => (S.card.factorial : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have e : nodes ∅ = fun _ => 1 := by funext x; simp [nodes]
    rw [e]
    exact ⟨contDiff_const,by simp⟩
  | @insert a S ha ih =>
    have eq : nodes (insert a S) = fun x => (x-a)*nodes S x := by
      funext x
      rw [nodes,Finset.prod_insert ha,nodes]
    rw [eq,Finset.card_insert_of_notMem ha]
    refine ⟨(contDiff_id.sub contDiff_const).mul ih.1,?_⟩
    rw [diff_linear ih.1,iteratedDeriv_succ,ih.2]
    simp [Nat.factorial_succ]

/-- Real interpolation remainder at a finite set of distinct zeros. -/
theorem remainder {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B x : ℝ} (hx : |x| ≤ B)
    (S : Finset ℝ) (hs : ∀ y ∈ S, |y| ≤ B) (hz : ∀ y ∈ S, f y = 0) :
    ∃ y : ℝ, |y| ≤ B ∧ f x * (S.card.factorial : ℝ) =
      iteratedDeriv S.card f y * ∏ a ∈ S, (x-a) := by
  classical
  have zero (z : ℝ) (h : z ∈ S) : nodes S z = 0 := Finset.prod_eq_zero h (sub_self _)
  by_cases h : x ∈ S
  · refine ⟨x,hx,?_⟩
    change f x * _ = _ * nodes S x
    rw [hz x h,zero x h,zero_mul,mul_zero]
  have hx' : nodes S x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (fun e => h (e.symm ▸ hz))
  let c := f x / nodes S x
  let g := f - (fun t => c * nodes S t)
  obtain ⟨hP,hD⟩ := monic_nodes S
  have hg : ContDiff ℝ ∞ g := hf.sub (contDiff_const.mul hP)
  have hg0 (z : ℝ) (he : z ∈ insert x S) : g z = 0 := by
    rcases Finset.mem_insert.mp he with rfl | hm
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hx').symm
    · simp [g,hz z hm,zero z hm]
  have bd (z : ℝ) (he : z ∈ insert x S) : |z| ≤ B := by
    rcases Finset.mem_insert.mp he with rfl | hm
    · exact hx
    · exact hs z hm
  have hc := Finset.card_insert_of_notMem h
  obtain ⟨y,hy,he⟩ := rolle_chain S.card hg ((insert x S).orderEmbOfFin hc)
    (Finset.orderEmbOfFin _ hc).strictMono
    (fun i => bd _ (Finset.orderEmbOfFin_mem _ hc i))
    (fun i => hg0 _ (Finset.orderEmbOfFin_mem _ hc i))
  have hle : (S.card : WithTop ℕ∞) ≤ ∞ := (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _)).le
  unfold g at he
  rw [iteratedDeriv_sub (hf.contDiffAt.of_le hle)
        ((contDiff_const.mul hP).contDiffAt.of_le hle),
      iteratedDeriv_const_mul (hP.contDiffAt.of_le hle),hD,sub_eq_zero] at he
  refine ⟨y,hy,?_⟩
  change f x * _ = _ * nodes S x
  rw [he,mul_right_comm c,show c * nodes S x = f x from div_mul_cancel₀ _ hx']

#print axioms remainder
end WindowSampling
