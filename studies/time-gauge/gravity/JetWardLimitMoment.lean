import JetWardLimitStrong

/-!
# What is needed if one measures only second moments?

The quadratic form on linear combinations of signal outputs is enough.
The proof is explicit about the polarization step. Diagonal single-profile
measurements alone are not identified with the polarized input.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 265000
set_option maxHeartbeats 1700000

namespace Stage
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : Stage V)

def moment (f g : R) (v : V) := -⟪v,A.bracket f g (A.bracket f g v)⟫_ℝ

theorem moment_sq (f g : R) (v : V) : A.moment f g v = ‖A.bracket f g v‖^2 := by
  rw [moment,A.skew,neg_neg,real_inner_self_eq_norm_sq]

theorem real_diagonal_zero (f g : R) (v : V) : ⟪v,A.bracket f g v⟫_ℝ = 0 := by
  have hh := A.skew f g v v
  linarith

end Stage

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {k : ℕ}

def FiniteMoments (A : Scheme E) (k : ℕ) : Prop :=
  ∀ f g : R, ∀ w : List R, w.length = k →
    ∃ r : ℝ, Tendsto (fun n => (A n).moment f g ((A n).word w)) atTop (𝓝 r)

def OffMoments (A : Scheme E) (k : ℕ) : Prop :=
  ∀ f g : R, Apart f g → ∀ w : List R, w.length = k →
    Tendsto (fun n => (A n).moment f g ((A n).word w)) atTop (𝓝 0)

theorem FiniteMoments.second (hm : FiniteMoments A k) : Second A k := by
  intro f g w hw
  obtain ⟨r,hr⟩ := hm f g w hw
  simp only [Stage.moment_sq] at hr
  obtain ⟨C,hc⟩ := hr.bddAbove_range
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,fun n => ?_⟩
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt (hc (Set.mem_range_self n))

theorem OffMoments.off (hm : OffMoments A k) : Off A k := by
  intro f g h w hw
  have ht := hm f g h w hw
  simpa only [Fades,Stage.moment_sq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

section
variable {ι : Type} [DecidableEq ι] [Fintype ι] {T : Net ι E}

/-- Norm-square differences, with both a profile sum and its infinitesimal
variation. All four vectors are finite sums at the same regulator. -/
def swing (T : Net ι E) (h : R) (f g : ι → R) (n : ℕ) : ℝ :=
  let Rf := response (fun _ => 1/2) h (T n) f
  let Rg := response (fun _ => 1/2) h (T n) g
  ‖T n f + T n g + (Rf+Rg)‖^2 - ‖T n f + T n g - (Rf+Rg)‖^2

def SquareWard (T : Net ι E) : Prop :=
  ∀ h f g, Tendsto (swing T h f g) atTop (𝓝 0)

def cross (T : Net ι E) (h : R) (f g : ι → R) (n : ℕ) : ℝ :=
  ⟪response (fun _ => 1/2) h (T n) f,T n g⟫_ℝ + ⟪T n f,response (fun _ => 1/2) h (T n) g⟫_ℝ

theorem swing_cross (T : Net ι E) (h : R) (f g : ι → R) (n : ℕ) :
    swing T h f g n = 2 * cross T h f f n + 4 * cross T h f g n + 2 * cross T h g g n := by
  simp only [swing,cross,← real_inner_self_eq_norm_sq,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right]
  rw [real_inner_comm (T n f) (response _ h _ f),real_inner_comm (T n g) (response _ h _ g),
    real_inner_comm (T n g) (response _ h _ f),real_inner_comm (T n f) (response _ h _ g)]
  ring

theorem cross_swing (T : Net ι E) (h : R) (f g : ι → R) (n : ℕ) :
    cross T h f g n =
      (swing T h f g n - swing T h f f n / 4 - swing T h g g n / 4) / 4 := by
  simp only [swing_cross]
  ring

theorem square_iff : SquareWard T ↔ FullSpatial T := by
  constructor
  · intro hs h f g
    change Tendsto (cross T h f g) atTop (𝓝 0)
    have he := (((hs h f g).sub ((hs h f f).div_const 4)).sub ((hs h g g).div_const 4)).div_const 4
    rw [show cross T h f g = _ from funext (cross_swing T h f g)]
    simpa only [zero_div,sub_zero] using he
  · intro hs h f g
    have ht (v w) : Tendsto (cross T h v w) atTop (𝓝 0) := hs h v w
    have he := (((ht f f).const_mul 2).add ((ht f g).const_mul 4)).add ((ht g g).const_mul 2)
    rw [show swing T h f g = _ from funext (swing_cross T h f g)]
    simpa only [mul_zero,add_zero] using he

end

theorem Ordered.moment_limit (hd : OffMoments A k) (hc : FiniteMoments A k)
    (hr : Lower (Ordered.out A k)) (hs : SquareWard (Ordered.out A k))
    (f g : R) (w : List R) (hw : w.length = k) :
    Tendsto (fun n => (A n).moment f g ((A n).word w)) atTop (𝓝 0) := by
  have hz := Ordered.strong hd.off hc.second hr (square_iff.mp hs) f g w hw
  unfold Fades at hz
  simpa only [Stage.moment_sq,zero_pow (by decide : 2 ≠ (0:ℕ))] using hz.pow 2

#print axioms Stage.moment_sq
#print axioms square_iff
#print axioms Ordered.moment_limit
end ADM.Quantum.JetWard.Regulated
