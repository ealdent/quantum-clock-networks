import TorusHomogeneousClock
import ADMSylvester

/-! # Detect shear change even allowing spatial reparametrizations

The coordinate map on the cover is x ↦ x + X(x), with periodic X.
The proof only uses pullback equalities for this map and for a map of the
same kind in the opposite direction. They need not be assumed inverse.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
open scoped Matrix
open LatticeChart (shifted constant_entry)
variable {q : Tensor R}

/-- Pullback on the universal cover, including an overall metric multiplier.
The rows of the Jacobian correspond to the domain tangent indices. -/
def Pulls (X : Vec R) (a : ℝ) (q p : Tensor R) : Prop :=
  ∀ (x : Point) (i j : I), eval x (p i j) =
    a * ∑ k, eval x ((delta + jac chart X : Tensor R) i k) *
      ∑ l, eval x ((delta + jac chart X : Tensor R) j l) *
        eval (x + fun r => eval x (X r)) (q k l)

theorem Pulls.constant {X : Vec R} {a : ℝ} {p : Tensor R}
    (h : Pulls X a q p) (hc : ∀ v, shifted v q = q) :
    p = a • ADM.both (delta + jac chart X : Tensor R) q := by
  have he (x y : Point) (k l : I) : eval y (q k l) = eval x (q k l) := by
    rw [constant_entry (fun v => (hc v).symm) k l,map_smul,map_smul,map_one,map_one]
  funext i j
  apply eval_ext
  intro x
  rw [h x i j]
  simp only [he x (x + fun r => eval x (X r)),Pi.smul_apply,ADM.both,map_smul,smul_eq_mul,
    map_sum,map_mul]

/-- The linear terms disappear after spatial averaging. -/
private theorem pull_avg (X : Vec R) (hc : ∀ v, shifted v q = q) (i : I) :
    avg (ADM.both (delta + jac chart X : Tensor R) q i i) =
      avg (q i i) + avg (ADM.both (jac chart X) q i i) := by
  have hj (k l : I) : avg (jac chart X i k * q l k) = 0 := by
    rw [constant_entry (fun v => (hc v).symm) l k, mul_smul_comm,mul_one,map_smul,
      jac,stokes,smul_zero]
  have hh (k l : I) : avg (jac chart X i k * q k l) = 0 := by
    rw [constant_entry (fun v => (hc v).symm) k l,mul_smul_comm,mul_one,map_smul,
      jac,stokes,smul_zero]
  have h₁ : avg (act (jac chart X) q i i) = 0 := by simp [act,map_sum,hh]
  have h₂ : avg (act q (transpose (jac chart X)) i i) = 0 := by
    simp only [act,map_sum,transpose]
    exact Finset.sum_eq_zero fun k _ => by rw [mul_comm,hj]
  rw [both_act,transpose_add,sym_transpose delta_sym,act_add,act_delta,add_act,delta_act,
    act_add,← both_act]
  simp only [Pi.add_apply,map_add,h₁,h₂,zero_add,add_zero]

private theorem quadratic_eval (X : Vec R) (i : I) (x : Point) :
    eval x (ADM.both (jac chart X) q i i) =
      let r := fun k => eval x (jac chart X i k)
      star r ⬝ᵥ (atPoint q x *ᵥ r) := by
  dsimp only
  rw [star_trivial]
  simp only [ADM.both,map_sum,map_mul,Matrix.mulVec,dotProduct,atPoint,Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private theorem quadratic_positive (X : Vec R) (i : I)
    (hq : ∀ x, (atPoint q x).PosDef) (hn : jac chart X i ≠ 0) :
    0 < avg (ADM.both (jac chart X) q i i) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  obtain ⟨x,hx⟩ : ∃ x, eval x (jac chart X i k) ≠ 0 := by
    by_contra! he
    exact hk (eval_ext fun y => by rw [he,Pi.zero_apply,map_zero])
  apply avg_pos_of_point _ _ x
  · rw [quadratic_eval]
    exact (hq x).2 _ (fun he => hx (congrFun he k))
  · intro y
    rw [quadratic_eval]
    exact (hq y).posSemidef.2 _

private theorem pull_bound (X : Vec R) (hc : ∀ v, shifted v q = q)
    (hq : ∀ x, (atPoint q x).PosDef) (i : I) :
    avg (q i i) ≤ avg (ADM.both (delta + jac chart X : Tensor R) q i i) := by
  rw [pull_avg X hc]
  by_cases he : jac chart X i = 0
  · have hz : ADM.both (jac chart X) q i i = 0 := by simp [ADM.both,he]
    simp [hz]
  · exact le_add_of_nonneg_right (quadratic_positive X i hq he).le

#print axioms Pulls.constant
#print axioms pull_bound


/-- Mutual pullbacks force the displacement gradient to vanish on the flat
torus. Positive definiteness makes the row-wise excess energy strict. -/
theorem pull_rigid {p : Tensor R} {a : ℝ} {X Y : Vec R}
    (hc : ∀ v, shifted v q = q) (hd : ∀ v, shifted v p = p)
    (hq : ∀ x, (atPoint q x).PosDef) (hp : ∀ x, (atPoint p x).PosDef)
    (ha : 0 < a) (hf : Pulls X a q p) (hg : Pulls Y a⁻¹ p q) :
    jac chart X = 0 ∧ p = a • q := by
  have he := hf.constant hc
  have hj : jac chart X = 0 := by
    funext i
    by_contra hn
    have ht := quadratic_positive X i hq hn
    have h₁ : a * avg (q i i) < avg (p i i) := by
      rw [he,Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul,pull_avg X hc]
      exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ ht) ha
    have h₂ : avg (p i i) ≤ a * avg (q i i) := by
      rw [hg.constant hd,Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul,
        mul_inv_cancel_left₀ ha.ne']
      exact pull_bound Y hd hp i
    exact h₁.not_ge h₂
  rw [hj,add_zero,delta_both] at he
  exact ⟨hj,he⟩

/-- No two distinct readings can be the same metric in periodic coordinates,
even allowing a common change of scale. Both coordinate maps are supplied
by their periodic displacements and their tensor pullback laws. -/
theorem Clock.no_pullback {ε p : ℝ} {γ : ℝ → State} {j : Fin 5}
    (h : Clock u j p ε γ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (-ε) ε)
    (ht₂ : t₂ ∈ Ioo (-ε) ε) (hne : t₁ ≠ t₂) (X Y : Vec R) {a : ℝ} (ha : 0 < a) :
    ¬(Pulls X a (u.q (γ t₁)) (u.q (γ t₂)) ∧
      Pulls Y a⁻¹ (u.q (γ t₂)) (u.q (γ t₁))) := by
  rintro ⟨hf,hg⟩
  have he := pull_rigid ((h.pure _ ht₁).metric_shift (h.inside _ ht₁))
    ((h.pure _ ht₂).metric_shift (h.inside _ ht₂))
    (positive_definite (u.z (γ t₁))) (positive_definite (u.z (γ t₂))) ha hf hg
  apply hne
  apply h.strict.injOn ht₁ ht₂
  rw [signal,signal,he.2,reading_scale _ _ ha.ne']

#print axioms pull_rigid
#print axioms Clock.no_pullback

end ADM.Quantum.TorusAtlas.Homogeneous
