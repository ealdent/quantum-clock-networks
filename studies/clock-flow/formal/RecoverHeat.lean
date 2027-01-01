import ClockFlow.NormalProduct
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Recover the real group from its heat kernel. We only need the continuous
functional calculus plus dense range of the square. -/
noncomputable section
namespace ClockFlow.Heat
open NormedSpace
variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    [NormedAlgebra ℂ R] [StarModule ℂ R] [CompleteSpace R] {A B T X : R}

def pos (K : Set ℂ) : C(K,ℂ) := ContinuousMap.restrict K (.id ℂ)

structure Spectrum (K : Set ℂ) (C₂ : R) (U : ℝ → R) where
  act : C(K,ℂ) →ₐ[ℂ] R
  cont : Continuous act
  real : star (pos K) = pos K
  eval : act (pos K) = C₂
  dense : ∀ x y, x*C₂ = y*C₂ → x = y
  damped : ∀ t, ∃ f, U t*C₂ = act f

variable {K J : Set ℂ} [CompactSpace K] [CompactSpace J] {U V : ℝ → R}

omit [StarRing R] [CStarRing R] [StarModule ℂ R] [CompleteSpace R] in
theorem Spectrum.central (d : Spectrum K A U) (m : Commute X A) (f : C(K,ℂ)) :
    Commute X (d.act f) := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    change Commute X (d.act (algebraMap ℂ _ r))
    rw [AlgHom.commutes]
    exact (Algebra.commutes _ _).symm
  | id =>
    change Commute X (d.act (pos K))
    rw [d.eval]
    exact m
  | star_id =>
    change Commute X (d.act (star (pos K)))
    rw [d.real,d.eval]
    exact m
  | add f g a b =>
    rw [map_add]
    exact a.add_right b
  | mul f g a b =>
    rw [map_mul]
    exact a.mul_right b
  | frequently f hf =>
    have h : IsClosed {g : C(K,ℂ) | X*d.act g=d.act g*X} := isClosed_eq ((continuous_const (y := X)).mul d.cont) (d.cont.mul (continuous_const (y := X)))
    have t := h.mem_of_frequently_of_tendsto (f := _root_.id) (b := nhds f) (x := f)
      (hf.mono (fun _ g => g)) Filter.tendsto_id
    exact t

omit [StarRing R] [CStarRing R] [StarModule ℂ R] [CompleteSpace R] in
theorem Spectrum.recover (d : Spectrum K A U) (m : Commute X A) (t : ℝ) :
    Commute X (U t) := by
  obtain ⟨f,e⟩ := d.damped t
  apply d.dense
  rw [mul_assoc,mul_assoc,m.eq,← mul_assoc (U t),e,(d.central m f).eq]

theorem square_test (d : Spectrum K (A*A) U) (g : Spectrum J (B*B) V)
    (a : star A = A) (b : star B = B) (e : X*star X = 1)
    (m : A*B=B*A*X) (u v : ℝ) : Commute (U u) (V v) :=
  g.recover (d.recover (product a b e m).symm u).symm v

end ClockFlow.Heat
