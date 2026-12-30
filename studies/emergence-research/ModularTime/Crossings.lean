import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A transverse coincidence of two clock readings is isolated in the
plane of the two times. Countability requires no bound on recurrence
and no regular assignment of timestamps to the common observations. -/
namespace ModularTime.Time
open Set Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℝ → E} {u v : E} {a b x y : ℝ}

theorem collide (ha : 0 < a) (hb : 0 < b) (h : ‖u‖ = a) (k : ‖v‖ = b)
    (ex : u ≠ (a/b) • v) (ey : u ≠ (-(a/b)) • v)
    (same : x • u = y • v) : x = 0 ∧ y = 0 := by
  have p := congrArg norm same
  rw [norm_smul, norm_smul, h, k, Real.norm_eq_abs, Real.norm_eq_abs] at p
  by_cases e : x = 0
  · rw [e,abs_zero,zero_mul] at p
    exact ⟨e,abs_eq_zero.mp ((mul_eq_zero.mp p.symm).resolve_right hb.ne')⟩
  have q : u = (y/x) • v := by
    apply smul_right_injective E e
    change x • u = x • (y/x) • v
    rw [smul_smul, show x*(y/x)=y by field_simp, same]
  have t : |y/x| = a/b := by
    rw [abs_div, div_eq_div_iff (abs_ne_zero.mpr e) hb.ne']
    linarith
  rcases (abs_eq (div_nonneg ha.le hb.le)).mp t with r|r
  · exact (ex (by rw [q,r])).elim
  exact (ey (by rw [q,r])).elim

theorem transverse (df : HasDerivAt f u x) (dg : HasDerivAt g v y)
    (ha : 0 < a) (hb : 0 < b) (h : ‖u‖ = a) (k : ‖v‖ = b)
    (ex : u ≠ (a/b) • v) (ey : u ≠ (-(a/b)) • v) :
    ∀ᶠ z : ℝ × ℝ in 𝓝[≠] (x,y), f z.1 ≠ g z.2 := by
  let L : (ℝ × ℝ) →L[ℝ] E :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    ((1 : ℝ →L[ℝ] ℝ).smulRight v).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have d : HasFDerivAt (fun z : ℝ × ℝ => f z.1 - g z.2) L (x,y) :=
    (df.hasFDerivAt.comp (x,y) hasFDerivAt_fst).sub
      (dg.hasFDerivAt.comp (x,y) hasFDerivAt_snd)
  have hil : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z eq
    change z.1 • u - z.2 • v = 0 at eq
    obtain ⟨p,q⟩ := collide ha hb h k ex ey (sub_eq_zero.mp eq)
    exact Prod.ext p q
  obtain ⟨K, -, i⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hil
  have g₀ : ∃ C : ℝ, ∀ z, ‖z‖ ≤ C * ‖L z‖ :=
    ⟨K,fun z => by simpa using i.le_mul_dist z 0⟩
  exact (d.eventually_ne (c := 0) g₀).mono fun _ t => sub_ne_zero.mp t

def meets (f g : ℝ → E) (A B : E → E) (c : ℝ) : Set (ℝ × ℝ) :=
  {z | f z.1 = g z.2 ∧ A (f z.1) ≠ c • B (g z.2) ∧ A (f z.1) ≠ (-c) • B (g z.2)}

structure Run (f : ℝ → E) (A : E → E) (a : ℝ) : Prop where
  positive : 0 < a
  moves : ∀ t, HasDerivAt f (A (f t)) t
  speed : ∀ t, ‖A (f t)‖ = a

variable {A B : E → E}

theorem crossings (p : Run f A a) (q : Run g B b) :
    (meets f g A B (a/b)).Countable := by
  apply IsLindelof.of_coe.countable
  apply discreteTopology_subtype_iff.mpr
  rintro ⟨x,y⟩ ⟨_,ex,ey⟩
  rw [inf_principal_eq_bot]
  have o := transverse (p.moves x) (q.moves y) p.positive q.positive
    (p.speed x) (q.speed y) ex ey
  exact o.mono fun _ hz h => hz h.1

end
end ModularTime.Time
