import ClockFlow.Circle
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! A complex amplitude at one cut suffices to parameterize all solutions
with real diagonal loads, including principal compressions. A dimension
obstruction for hidden mediators follows without requiring a gapped ground. -/
noncomputable section
namespace ClockFlow
open Module

variable {P M E : Type*} {c : ℂ} {d : P → ℂ} {l : List P}

/-- The allowed pairs include a real load or a Dirichlet site X = 0.
The latter lets us remove any sites in a principal compression. -/
def Passive (x w : ℂ) : Prop :=
  x = 0 ∨ ∃ t : ℂ, star t = t ∧ w = t*x

theorem zero_face {x w r : ℂ} (hr : star r = r) (hc : star c = -c) (hn : c ≠ 0)
    (p : Passive x w) (z : x + r • w - c • w = 0) : x = 0 ∧ w = 0 := by
  have diff : r - c ≠ 0 := by
    intro e
    have a := sub_eq_zero.mp e
    rw [a, hc] at hr
    apply hn
    linear_combination -hr/2
  simp only [smul_eq_mul] at z
  rcases p with a | ⟨t,ht,a⟩
  · subst x
    refine ⟨rfl, (mul_eq_zero.mp (show (r-c)*w = 0 by linear_combination z)).resolve_left diff⟩
  subst w
  have e : (1 + (r-c)*t)*x = 0 := by linear_combination z
  have b : 1 + (r-c)*t ≠ 0 := by
    intro bad
    have v := congrArg star bad
    simp only [star_add, star_one, star_mul, star_sub, ht, hr, hc, star_zero] at v
    have f : 2*c*t = 0 := by linear_combination v - bad
    have et := (mul_eq_zero.mp f).resolve_left (mul_ne_zero two_ne_zero hn)
    simp [et] at bad
  have ex := (mul_eq_zero.mp e).resolve_left b
  simp [ex]

theorem zero_chain (hd : ∀ i, star (d i) = d i) (hc : star c = -c) (hn : c ≠ 0)
    {X w : P → ℂ} (pass : ∀ i, Passive (X i) (w i)) {u : ℂ}
    (eqn : Links c (fun i => X i + d i • w i) w l 0 u) :
    (∀ i ∈ l, X i = 0 ∧ w i = 0) ∧ u = 0 := by
  induction l with
  | nil => exact ⟨by simp, eqn⟩
  | cons i l ih =>
    rw [Links] at eqn
    obtain ⟨hx,hw⟩ := zero_face (hd i) hc hn (pass i) eqn.1
    have h := eqn.2
    simp only [hx, hw, smul_zero, add_zero] at h
    obtain ⟨tail,hu⟩ := ih h
    refine ⟨?_,hu⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | m
    · exact ⟨hx,hw⟩
    · exact tail j m

/-- If B vanishes, assume the main sites can carry only real diagonal
loads or are absent. This covers any factorization through M hidden modes.
No linearity of the witness selecting the diagonal coefficients is needed. -/
theorem mediated_bound [Fintype M] [AddCommGroup E] [Module ℂ E]
    (X w : E →ₗ[ℂ] (P → ℂ)) (inj : Function.Injective X)
    (B : E →ₗ[ℂ] (M → ℂ)) (pass : ∀ y, B y = 0 → ∀ i, Passive (X y i) (w y i))
    {i : P} (covers : ∀ j, j ∈ i :: l)
    (hd : ∀ j, star (d j) = d j) (hc : star c = -c) (hn : c ≠ 0)
    (route : ∀ y, Around c d (X y) (w y) (i :: l)) :
    finrank ℂ E ≤ Fintype.card M + 1 := by
  let cut : E →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (X + (d i - c) • w)
  have good : Function.Injective (B.prod cut) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have by0 : B y = 0 := congrArg Prod.fst hy
    have cy0 : cut y = 0 := congrArg Prod.snd hy
    have e : X y i + d i • w y i - c • w y i = 0 := by
      change X y i + (d i - c) • w y i = 0 at cy0
      rw [sub_smul] at cy0
      rw [← add_sub_assoc] at cy0
      exact cy0
    obtain ⟨u,hu⟩ := route y
    have z : u = 0 := hu.1.symm.trans e
    subst u
    have oh := zero_chain hd hc hn (pass y by0) hu
    apply inj
    rw [map_zero]
    exact funext fun j => (oh.1 j (covers j)).1
  simpa only [finrank_prod, finrank_pi, finrank_self] using
    LinearMap.finrank_le_finrank_of_injective good

/-- A universal passive sector is at most one dimensional. In particular
any repeated eigenvalue of any real diagonal perturbation is excluded. -/
theorem simple [AddCommGroup E] [Module ℂ E]
    (X w : E →ₗ[ℂ] (P → ℂ)) (inj : Function.Injective X)
    (pass : ∀ y i, Passive (X y i) (w y i))
    {i : P} (covers : ∀ j, j ∈ i :: l)
    (hd : ∀ j, star (d j) = d j) (hc : star c = -c) (hn : c ≠ 0)
    (route : ∀ y, Around c d (X y) (w y) (i :: l)) :
    finrank ℂ E ≤ 1 := by
  simpa using mediated_bound (M := Empty) X w inj 0 (fun y _ => pass y)
    covers hd hc hn route

/-- The full device needs at least N-1 scalar hidden modes when there are
no direct couplings between different visible sites. -/
theorem hidden [Fintype P] [Fintype M]
    (w : (P → ℂ) →ₗ[ℂ] (P → ℂ)) (B : (P → ℂ) →ₗ[ℂ] (M → ℂ))
    (pass : ∀ y, B y = 0 → ∀ i, Passive (y i) (w y i))
    {i : P} (covers : ∀ j, j ∈ i :: l)
    (hd : ∀ j, star (d j) = d j) (hc : star c = -c) (hn : c ≠ 0)
    (route : ∀ y, Around c d y (w y) (i :: l)) :
    Fintype.card P ≤ Fintype.card M + 1 := by
  simpa only [finrank_pi] using mediated_bound LinearMap.id w Function.injective_id B pass
    covers hd hc hn route

end ClockFlow
