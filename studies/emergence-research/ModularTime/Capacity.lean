import ModularTime.Prediction
import ModularTime.Packing
import Frontiers.path_capacity.extensions.BinaryTangent

/-! Mixed stationary-clock Holevo bound for all finite arrays. Use the
energy basis for the signal, an eigenbasis of the complementary state for
the marks, and an arbitrary predictor basis. All logarithms are natural. -/
namespace ModularTime.Mixed.Experiment
open Real Finset ClockStationary PathQubit Filter
open scoped Topology
noncomputable section
variable {I J K T : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype T]
  {A : Experiment I J K} {μ : Dates T}
  {E : I → ℝ} {s d k B : ℝ}

/-- Energy prediction error for the particular orthonormal readout V. -/
def risk (A : Experiment I J K) (E : I → ℝ) (y : K → ℝ) :=
  A.cost (fun i j => (E i-y j)^2)

def information (A : Experiment I J K) := Mixed.entropy A.p - Mixed.entropy A.s

theorem scale_cost (y : K → ℝ) :
    A.cost (fun i j => k*(E i-y j)^2) = k*A.risk E y := by
  unfold risk cost
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact sum_congr rfl fun _ _ => by ring

theorem partition (g : Gap μ E A.u d) (y : K → ℝ)
    (hk : 2 ≤ k) (h : Majorant k B) :
    A.information ≤ k*A.risk E y + log (B-d/1000*kernel (k-2) 1) ∧
    0 < B-d/1000*kernel (k-2) 1 := by
  have v := lower_base g.lo g.hi h
  have u := mul_nonneg (small g.lo g.hi).1 (gpos (k-2) 1).le
  unfold rest at u
  unfold gain at v
  have p : 0 < B-d/1000*kernel (k-2) 1 := by
    linarith only [v,u,mul_pos (ClockStationary.positive cutoff) (gpos (k-2) 1)]
  have est : A.Estimate (fun i j => k*(E i-y j)^2) (B-d/1000*kernel (k-2) 1) := by
    intro j b
    simpa only [kernel,neg_mul,weights] using (g.shift (y j)).gaussian hk h b
  have t := A.predict _ p est
  rw [scale_cost] at t
  exact ⟨t,p⟩

theorem all_lengths (h : Coupled μ E A.u) (y : K → ℝ) :
    A.information ≤ log 2 - 1/2 + 2*A.risk E y := by
  obtain ⟨d,g⟩ := h.gap
  have m : Majorant 2 peak := fun _ _ z => ClockStationary.split z
  obtain ⟨a,p⟩ := partition g y le_rfl m
  have l := log_le_log p (sub_le_self _ (mul_nonneg (by linarith [g.lo])
    (gpos _ _).le))
  rw [peak,log_mul (by norm_num) (exp_pos _).ne',log_exp] at l
  unfold peak at a
  linarith only [a,l]

theorem tangent (p : 0 < s) (b : s ≤ 1) :
    ∃ k : ℝ, 2 ≤ k ∧ Majorant k (exp (ent s-k*s/4)) := by
  rcases b.eq_or_lt with e|e
  · subst s
    refine ⟨2,le_rfl,?_⟩
    have q : exp (ent 1-2*1/4) = peak := by
      rw [show ent 1 = log 2 by simp [ent,rad,binEntropy_two_inv],exp_sub,peak,
        exp_log (by norm_num),exp_neg,← div_eq_mul_inv]
      norm_num
    rw [q]
    exact fun _ _ z => ClockStationary.split z
  have a : s ∈ Set.Ioo (0:ℝ) 1 := ⟨p,e⟩
  refine ⟨temp s, coefficient a,fun u v eq => ?_⟩
  exact (log_le_iff_le_exp (add_pos (gpos _ _) (gpos _ _))).mp (binary_envelope a eq)

/-- Stability with explicit motion and gap penalties. The first penalty
uses the actual predictor risk. The second controls the least coupled gap. -/
theorem deficit (g : Gap μ E A.u d) (y : K → ℝ) (hk : 2 ≤ k)
    (h : Majorant k (exp (ent s-k*s/4))) :
    k*(s/4-A.risk E y) + (d/1000*kernel (k-2) 1)/exp (ent s-k*s/4)
      ≤ ent s - A.information := by
  let X := exp (ent s-k*s/4)
  let e := d/1000*kernel (k-2) 1
  have px : 0 < X := exp_pos _
  obtain ⟨a,p⟩ := partition g y hk h
  have b := log_le_sub_one_of_pos (div_pos p px)
  change log ((X-e)/X) ≤ _ at b
  rw [log_div p.ne' px.ne',show log X = ent s-k*s/4 by rw [show X = _ from rfl,log_exp],
    sub_div,div_self px.ne'] at b
  change A.information ≤ _ + log (X-e) at a
  change k*(s/4-A.risk E y)+e/X ≤ _
  linarith only [a,b]

theorem positive_length (g : Gap μ E A.u d) (y : K → ℝ)
    (a : 0 < s) (b : s ≤ 1) (budget : 4*A.risk E y ≤ s) :
    A.information ≤ ent s ∧
      (A.information = ent s → 4*A.risk E y = s ∧ d = 0 ∧ ∀ i, μ.y i = π/2) := by
  obtain ⟨k,hk,h⟩ := tangent a b
  have t := deficit g y hk h
  have pk : 0 < k := by linarith
  have z := mul_nonneg pk.le (show 0 ≤ s/4-A.risk E y by linarith)
  have m := div_nonneg (mul_nonneg (show 0 ≤ d/1000 by linarith [g.lo])
    (gpos (k-2) 1).le) (exp_pos (ent s-k*s/4)).le
  refine ⟨by linarith,fun eq => ?_⟩
  have j : d = 0 := by
    by_contra e
    have v := div_pos (mul_pos (show 0 < d/1000 by linarith [lt_of_le_of_ne g.lo (Ne.symm e)])
      (gpos (k-2) 1)) (exp_pos (ent s-k*s/4))
    linarith only [v,t,z,eq]
  have f : 4*A.risk E y = s := by
    by_contra e
    have u := mul_pos pk (show 0 < s/4-A.risk E y by linarith [lt_of_le_of_ne budget e])
    linarith only [u,t,m,eq]
  refine ⟨f,j,fun i => ?_⟩
  have r := μ.concentrate (g := 1+d) (by linarith) (g.root (by linarith))
  have v : μ.slack = 0 := by rw [j] at r; linarith [μ.slack_pos]
  have q := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ =>
    mul_nonneg (μ.pos j).le (sub_nonneg.mpr (μ.hi j)))).mp v i (mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (μ.pos i).ne')).symm

/-- Sharp upper curve. The scale variable s is four times the allowed
squared length in units of π. The marks need not be collinear. -/
theorem capacity (h : Coupled μ E A.u) (y : K → ℝ) (a : 0 ≤ s) (b : s ≤ 1)
    (budget : 4*A.risk E y ≤ s) : A.information ≤ ent s ∧
    (0 < s → A.information = ent s → 4*A.risk E y = s ∧ ∀ i, μ.y i = π/2) := by
  obtain ⟨d,g⟩ := h.gap
  rcases a.eq_or_lt with z|z
  · subst s
    refine ⟨?_,fun p => p.false.elim⟩
    apply ge_of_tendsto (ent_cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht hu
    have u : 0 < t := ht
    exact (positive_length g y u (le_of_lt hu) (budget.trans u.le)).1
  obtain ⟨l,t⟩ := positive_length g y z b budget
  exact ⟨l,fun _ e => ⟨(t e).1,(t e).2.2⟩⟩

end
end ModularTime.Mixed.Experiment
