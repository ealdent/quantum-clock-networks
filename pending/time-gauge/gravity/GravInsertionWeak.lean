import GravInsertionBudget

/-! # Weak lower semicontinuity and a bound on the variance flux -/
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

variable {ι : Type*}

def Weak (l : Filter ι) (a : ι → Space) (x : Space) :=
  ∀ v : Space, Tendsto (fun i => ⟪a i,v⟫_ℂ) l (𝓝 ⟪x,v⟫_ℂ)

variable {l : Filter ι} {a b : ι → Space} {x y : Space}

theorem Weak.strong (h : Tendsto a l (𝓝 x)) : Weak l a x :=
  fun _ => h.inner tendsto_const_nhds

theorem Weak.act (h : Weak l a x) (L : Space →L[ℂ] Space) :
    Weak l (fun i => L (a i)) (L x) := by
  intro v
  simp only [← L.adjoint_inner_right]
  exact h _

theorem Weak.sub (h : Weak l a x) (k : Weak l b y) :
    Weak l (fun i => a i - b i) (x-y) := by
  intro v
  simp only [inner_sub_left]
  exact (h v).sub (k v)

theorem Weak.scale (h : Weak l a x) (z : ℂ) :
    Weak l (fun i => z • a i) (z • x) := by
  intro v
  simp only [inner_smul_left]
  exact (h v).const_mul _

theorem Weak.bound (h : Weak l a x) {B : ℝ} (hB : ∃ᶠ i in l, ‖a i‖^2 ≤ B) :
    ‖x‖^2 ≤ B := by
  by_cases hx : x = 0
  · obtain ⟨i,hi⟩ := hB.exists
    rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact (sq_nonneg _).trans hi
  have j : ‖⟪x,x⟫_ℂ‖^2 ≤ B * ‖x‖^2 := by
    refine le_of_tendsto_of_frequently (((h x).norm).pow 2) ?_
    refine hB.mono fun i hi => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    sq (‖x‖^2)] at j
  exact le_of_mul_le_mul_right j (sq_pos_of_pos (norm_pos_iff.mpr hx))

variable {u : Interaction} {r : Critical u} {c : ι → Test u} {V : Bivariate → Space}

/-- Convergence is tested on *every* representative. No descent at any
individual index is required. -/
def Incoming (u : Interaction) (r : Critical u) (l : Filter ι)
    (c : ι → Test u) (V : Bivariate → Space) : Prop :=
  ∀ p : Test u, Weak l (fun i => packet u r (multiply u (c i) p)) (V (universal u r p))

theorem Incoming.weak_difference (h : Incoming u r l c V) (q : ℂ[X]) (n : ℕ) :
    Weak l (fun i => difference q n
        (packet u r (multiply u (c i) (sample u q n))) (packet u r (c i)))
      (difference q n (V ((n:ℂ) • C q)) (V 1)) := by
  have a := h (sample u q n)
  rw [sample_class] at a
  have b := h (start _)
  rw [universal_unit] at b
  have e (i : ι) : packet u r (multiply u (c i) (start _)) = packet u r (c i) := by
    rw [packet_apply,packet_apply]
    apply congrArg J
    apply real_ext
    intro w
    rw [universal_eval,universal_eval,physical_at,physical_at]
    change poly (surface u r w (OrderTest.times (c i) (start _))) = _
    rw [surface_mul,surface_start,mul_one]
  simp only [e] at b
  exact (a.act (suppress q).act).sub ((b.act (attenuate q).act).scale _)

theorem Incoming.test (h : Incoming u r l c V) {B : ℝ}
    (hB : ∃ᶠ i in l, budget u r (c i) ≤ B) (q : ℂ[X]) (n : ℕ) :
    ‖difference q n (V ((n:ℂ) • C q)) (V 1)‖^2 ≤ (n:ℝ) * B := by
  apply (h.weak_difference q n).bound
  exact hB.mono fun i hi =>
    (estimate u r q n (c i)).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n))
#print axioms Weak.strong
#print axioms Weak.act
#print axioms Weak.sub
#print axioms Weak.scale
#print axioms Weak.bound
#print axioms Incoming.weak_difference
#print axioms Incoming.test
end ADM.Quantum.GravJoint.Local
