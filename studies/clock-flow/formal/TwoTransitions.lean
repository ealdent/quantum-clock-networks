import ClockFlow.Spectator
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Two independent shifts with incommensurate logarithmic ratios suffice. -/
noncomputable section
namespace ClockFlow.Calibration
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e : E}

variable {f : ℝ → ℝ} {s t : ℝ}

def shifts (h : Rate f) : AddSubgroup ℝ where
  carrier := {s | Pass f s}
  zero_mem' := by
    change Pass f 0
    intro x
    rw [add_zero,h.origin,add_zero]
  add_mem' := by
    intro a b ha hb
    change Pass f a at ha
    change Pass f b at hb
    change Pass f (a+b)
    intro x
    rw [← add_assoc,hb,ha,hb,add_assoc]
  neg_mem' := by
    intro a ha
    change Pass f a at ha
    change Pass f (-a)
    intro x
    have l := ha (x+ -a)
    rw [add_assoc,neg_add_cancel,add_zero] at l
    rw [h.odd]
    linarith

def Incommensurate (s t : ℝ) : Prop :=
  ¬ ∃ (u : ℝ) (m n : ℤ), m • u = s ∧ n • u = t

theorem both (h : Rate f) (j : Incommensurate s t) (a : Pass f s) (b : Pass f t) :
    ∀ y, Pass f y := by
  have d : Dense (shifts h : Set ℝ) := by
    apply (shifts h).dense_or_cyclic.resolve_right
    rintro ⟨u,m⟩
    rw [← AddSubgroup.zmultiples_eq_closure] at m
    change s ∈ shifts h at a
    change t ∈ shifts h at b
    rw [m,AddSubgroup.mem_zmultiples_iff] at a b
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact j ⟨u,p,q,hp,hq⟩
  intro y x
  have c : IsClosed {z : ℝ | f (x+z) = f x + f z} :=
    isClosed_eq (h.cont.comp (continuous_const.add continuous_id)) (continuous_const.add h.cont)
  exact closure_minimal (s := (shifts h : Set ℝ)) (fun _ g => g x) c (d y)

theorem scale (h : Rate f) (p : ∀ y, Pass f y) :
    ∃ k : ℝ, 0 < k ∧ ∀ x, f x = x*k := by
  let a : ℝ →+ ℝ := ⟨⟨f,h.origin⟩,fun x y => p y x⟩
  have k := h.mono (show (0:ℝ) < 1 by norm_num)
  rw [h.origin] at k
  refine ⟨f 1,k,fun x => ?_⟩
  have l := map_real_smul a h.cont x 1
  rw [smul_eq_mul,mul_one,smul_eq_mul] at l
  exact l

theorem logarithmic {Y : E ≃ₗᵢ[ℂ] E}
    (h : Rate f) (j : Incommensurate s t)
    (a : Experiment U X e f s) (b : Experiment U Y e f t) :
    ∃ k : ℝ, 0 < k ∧ ∀ x, f x = x*k :=
  scale h (both h j (a.translate h) (b.translate h))

end ClockFlow.Calibration
