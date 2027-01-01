import GravInsertionWeak

/-! # Any bounded subsequence forces the variance reading to act diagonally -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open Weight
open HalfFock (P)
open HalfFock.Variance (poly moment)
open HalfFock.Insertion (cost probeSum probeSum_poly diagonal diagonal_nonneg)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {u : Interaction} {r : Critical u} {c : ι → Test u} {V : Bivariate → Space}

theorem Weak.unique {a : ι → Space} {x y : Space} (h : Weak l a x) (k : Weak l a y) :
    x = y :=
  ext_inner_right ℂ fun v => tendsto_nhds_unique (h v) (k v)

omit [l.NeBot] in
theorem Weak.add {a b : ι → Space} {x y : Space} (h : Weak l a x) (k : Weak l b y) :
    Weak l (fun i => a i + b i) (x+y) := by
  intro v
  simp only [inner_add_left]
  exact (h v).add (k v)

theorem Incoming.add (h : Incoming u r l c V) (p q : Bivariate) : V (p+q) = V p + V q := by
  obtain ⟨x,rfl⟩ := universal_surj u r p
  obtain ⟨y,rfl⟩ := universal_surj u r q
  have e := h (x+y)
  simp only [map_add] at e
  exact e.unique ((h x).add (h y))

theorem Incoming.smul (h : Incoming u r l c V) (a : ℂ) (p : Bivariate) : V (a • p) = a • V p := by
  obtain ⟨x,rfl⟩ := universal_surj u r p
  have e := h (a • x)
  simp only [map_smul] at e
  exact e.unique ((h x).scale a)

theorem force {x : Space} {B : ℝ} (h : ∀ n : ℕ, ‖(n:ℂ) • x‖^2 ≤ (n:ℝ) * B) : x = 0 := by
  by_contra hn
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
  obtain ⟨n,he⟩ := exists_nat_gt (max 0 (B/‖x‖^2))
  have hz := (le_max_left _ _).trans_lt he
  have hl := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt he)
  have k := h n
  rw [norm_smul,Complex.norm_natCast,mul_pow,pow_two (n:ℝ),mul_assoc] at k
  exact hl.not_ge (le_of_mul_le_mul_left k hz)

theorem Incoming.suppressed (h : Incoming u r l c V) {B : ℝ}
    (hB : ∃ᶠ i in l, budget u r (c i) ≤ B) (q : ℂ[X]) :
    (suppress q).act (V (C q)) = (attenuate q).act (V 1) := by
  apply sub_eq_zero.mp
  apply force (B:=B)
  intro n
  have e := h.test hB q n
  rw [h.smul,difference,map_smul,← smul_sub] at e
  exact e

theorem Incoming.scalar (h : Incoming u r l c V) {B : ℝ}
    (hB : ∃ᶠ i in l, budget u r (c i) ≤ B) (q : ℂ[X]) :
    ∀ᵐ t : ℝ ∂μ, V (C q) t = q.eval (t:ℂ) • V 1 t := by
  filter_upwards [(suppress q).ae_act (V (C q)),(attenuate q).ae_act (V 1)] with t a b
  rw [h.suppressed hB q,b] at a
  change (weight q t * q.eval (t:ℂ)) • V 1 t = weight q t • V (C q) t at a
  rw [← smul_smul] at a
  exact smul_right_injective _ (weight_ne q t) a.symm
#print axioms Weak.unique
#print axioms Weak.add
#print axioms Incoming.add
#print axioms Incoming.smul
#print axioms force
#print axioms Incoming.suppressed
#print axioms Incoming.scalar
end ADM.Quantum.GravJoint.Local
