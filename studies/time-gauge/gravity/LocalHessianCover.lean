import LocalHessianJet
import DensityCovMean
import HJHomogeneous

/-! # Natural density laws under positive scalar coordinate dilations

The torus maps are x ↦ k x + b with positive integral k. A pullback multiplies
each covariant metric slot by k², a scalar by 1 and each spatial derivative
by k. The mean is unchanged on the coefficient function, so a natural
weight-one density yields an integral multiplied by k³. For k greater than
one this is a covering hypothesis beyond invariance under diffeomorphisms. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

def pull (k : ℕ) (b : Point) : Module.End ℝ R where
  toFun f := ⟨fun x => eval ((k:ℝ) • x + b) f,
    (smooth f).comp ((contDiff_const.smul contDiff_id).add contDiff_const),by
      intro i x
      dsimp only
      rw [smul_add,add_right_comm]
      simp only [Nat.cast_smul_eq_nsmul ℝ]
      exact (periodic f i).nsmul k _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_eval (k : ℕ) (b x : Point) (f : R) :
    eval x (pull k b f) = eval ((k:ℝ) • x + b) f := rfl

theorem pull_d (k : ℕ) (b : Point) (i : I) (f : R) :
    chart.d i (pull k b f) = (k:ℝ) • pull k b (chart.d i f) := by
  apply eval_ext
  intro x
  have e (t : ℝ) : eval (x+t • axis i) (pull k b f) =
      eval (((k:ℝ) • x + b) + (t*(k:ℝ)) • axis i) f := by
    rw [pull_eval,smul_add,add_right_comm,smul_smul,mul_comm t]
  have h := hasDerivAt_axis i (pull k b f) x 0
  simp_rw [e] at h
  have u := (hasDerivAt_axis i f ((k:ℝ) • x + b) 0).comp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).mul_const (k:ℝ)) (zero_mul _).symm
  simp only [zero_smul,add_zero,one_mul,Function.comp_def] at h u
  rw [h.unique u,map_smul,pull_eval,smul_eq_mul,mul_comm]

theorem pull_word (k : ℕ) (b : Point) (w : List I) (f : R) :
    word w (pull k b f) = (k:ℝ)^w.length • pull k b (word w f) := by
  induction w with
  | nil => simp [word,Contact.partials]
  | cons i w h =>
    change chart.d i (word w (pull k b f)) =
      (k:ℝ)^(w.length+1) • pull k b (chart.d i (word w f))
    rw [h,Derivation.map_smul,pull_d,smul_smul,pow_succ]

theorem pull_avg {k : ℕ} (hk : 0 < k) (b : Point) (f : R) : avg (pull k b f) = avg f := by
  have h (i : I) (u : R) : avg (pull k b (chart.d i u)) = 0 := by
    have hv := stokes i (pull k b u)
    rw [pull_d,map_smul,smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by positivity)
  have e := DensityCov.average_unique (avg.comp (pull k b)) h f
  simpa only [LinearMap.comp_apply,show pull k b 1 = 1 from rfl,avg_one,smul_eq_mul,mul_one]
    using e

def rank : J → ℕ
  | none => 0
  | some _ => 2

def Related (k : ℕ) (b : Point) (z y : Q) : Prop :=
  ∀ j, y.val j = (k:ℝ)^(rank j) • pull k b (z.val j)

def Cover (F : Q → ℝ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ b : Point, ∀ z y : Q, Related k b z y → F y = (k:ℝ)^3 * F z

def Scale (F : Q → ℝ) : Prop := ∀ s z, F (rescale s z) = F z

/-- A local test on pairs of realizable finite jets, independent of whether
there is any globally defined covering relating the configurations. -/
def Natural (a : L) : Prop := ∃ n : ℕ, ∀ (r : ℝ), 0 < r → ∀ (z y : Q) (x p : Point),
  (∀ j : J, ∀ w : List I, w.length ≤ n →
    eval p (word w (y.val j)) = r^(rank j + w.length) * eval x (word w (z.val j))) →
  eval p (region.read y a) = r^3 * eval x (region.read z a)

theorem Natural.cover {a : L} (h : Natural a) : Cover (ofLabel a).val := by
  obtain ⟨n,h⟩ := h
  intro k hk b z y hy
  have he : region.read y a = (k:ℝ)^3 • pull k b (region.read z a) := by
    apply eval_ext
    intro p
    rw [map_smul,pull_eval,smul_eq_mul]
    apply h _ (by positivity)
    intro j w _
    rw [hy,word_smul,pull_word,map_smul,map_smul,pull_eval,pow_add,smul_eq_mul,
      smul_eq_mul,mul_assoc]
  change avg (region.read y a) = (k:ℝ)^3 * avg (region.read z a)
  rw [he,map_smul,pull_avg hk,smul_eq_mul]

theorem scale_of_zero {a : Integrated} (h : scaleAt a = 0) : Scale a.val := by
  intro s z
  have e := finite_weight s z (a := a) (r := 0) (by rw [h,zero_smul])
  simpa only [zero_mul,Real.exp_zero,one_mul] using e

#print axioms pull_avg
#print axioms Natural.cover
#print axioms scale_of_zero
end ADM.Quantum.LocalHessian
