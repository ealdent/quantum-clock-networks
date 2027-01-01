import Branchtime
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- **Every state of a universe with one size is exactly the sum of an expanding and a contracting universe.**

The setting: space is the same at every place, so gravity has one number, the size `a`. The state `Ψ a` gives the state of the content at the size `a`. The equation of Wheeler and DeWitt is then

`Ψ'' + (K² p² + 2 K h) Ψ = 0` (`Timeless`).

`p²` is the right side of Friedmann's equation times `a⁴`, in units of the Hubble constant. `h` is the energy of the content for conformal time, counted from the mean that stands in `p²`. For a body at rest it is the size times its energy. `K = 3 V c² H / (4 π G ħ)` is the action of the universe in units of `ħ`, for the volume `V` and the Hubble constant `H`. For a space as large as what we can see it is about `10 ^ 122`.

**What is proved.** `sum_is`: the state is the sum of `growing` and `shrinking`, each with its own quick phase. `parts`: these two are a pair in the sense of `Branches`. Both statements are exact. They hold for every solution, as long as `p > 0`, that is, between two sizes between which the universe does not stop.

That the state of a universe has two such parts is old (Vilenkin 1989). Massar and Parentani (1999) use this split for a universe with matter. What the other files add is a bound for all states.

What this does not show. There are no waves of gravity and no clumps. The energy `h` is taken from relativity. -/
namespace Onesize
open scoped InnerProductSpace
open Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The equation without time of a universe with one size `a`.** `G` is the slope of the state `Ψ` in the size. The number `K` is the action of the universe in units of `ħ`, `p²` is the right side of Friedmann's equation and `h` is the energy of the content for conformal time, counted from the mean that stands in `p²`. -/
structure Timeless (K : ℝ) (p : ℝ → ℝ) (h : ℝ → W →L[ℂ] W) (α β : ℝ) (Ψ G : ℝ → W) : Prop where
  slope : ∀ a ∈ Icc α β, HasDerivAt Ψ (G a) a
  law : ∀ a ∈ Icc α β, HasDerivAt G (-((K ^ 2 * p a ^ 2 : ℝ) • Ψ a + (2 * K : ℝ) • h a (Ψ a))) a

/-- The part of the state at the size `a` in which the universe expands. -/
noncomputable def growing (K : ℝ) (p σ : ℝ → ℝ) (Ψ G : ℝ → W) (a : ℝ) : W := turn (K * σ a) • (1 / 2 : ℂ) • ((√(p a) : ℂ) • Ψ a + (Complex.I * ((K * √(p a))⁻¹ : ℝ)) • G a)

/-- The part of the state at the size `a` in which the universe contracts. -/
noncomputable def shrinking (K : ℝ) (p σ : ℝ → ℝ) (Ψ G : ℝ → W) (a : ℝ) : W := turn (K * -σ a) • (1 / 2 : ℂ) • ((√(p a) : ℂ) • Ψ a - (Complex.I * ((K * √(p a))⁻¹ : ℝ)) • G a)

/-- The energy of the content for one step of the size. -/
noncomputable def pull (p : ℝ → ℝ) (h : ℝ → W →L[ℂ] W) (a : ℝ) : W →L[ℂ] W := ((p a)⁻¹ : ℝ) • h a

/-- What passes from the contracting part into the expanding one. -/
noncomputable def into (p p₁ : ℝ → ℝ) (h : ℝ → W →L[ℂ] W) (a : ℝ) : W →L[ℂ] W := (p₁ a / (2 * p a) : ℝ) • 1 - Complex.I • pull p h a

/-- What passes from the expanding part into the contracting one. -/
noncomputable def back (p p₁ : ℝ → ℝ) (h : ℝ → W →L[ℂ] W) (a : ℝ) : W →L[ℂ] W := (p₁ a / (2 * p a) : ℝ) • 1 + Complex.I • pull p h a

/-- **Every state is exactly the sum of an expanding and a contracting universe.** -/
theorem sum_is {K : ℝ} {p : ℝ → ℝ} (σ : ℝ → ℝ) (Ψ G : ℝ → W) {a : ℝ} (p0 : 0 < p a) :
    Ψ a = (((√(p a))⁻¹ : ℝ) : ℂ) • (turn (K * -σ a) • growing K p σ Ψ G a + turn (K * σ a) • shrinking K p σ Ψ G a) := by
  have r0 : (√(p a) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr p0).ne'
  have t1 : turn (K * -σ a) * turn (K * σ a) = 1 := by
    rw [← turn_add, mul_neg, add_neg_cancel, turn, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have t2 : turn (K * σ a) * turn (K * -σ a) = 1 := by rw [mul_comm, t1]
  rw [growing, shrinking, smul_smul (turn _) (turn _), smul_smul (turn _) (turn _), t1, t2, one_smul, one_smul, ← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul, smul_smul, smul_smul, Complex.ofReal_inv]
  rw [show (√(p a) : ℂ)⁻¹ * (1 / 2) * 2 * √(p a) = 1 by field_simp, one_smul]

/-- How the two halves move, before the turning is taken out. -/
theorem halves {K : ℝ} (K0 : 0 < K) {p p₁ : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} {α β : ℝ} {Ψ G : ℝ → W} (o : Timeless K p h α β Ψ G) {a : ℝ} (ha : a ∈ Icc α β) (p0 : 0 < p a) (dp : HasDerivAt p (p₁ a) a) :
    HasDerivAt (fun a => (√(p a) : ℂ) • Ψ a) (((p₁ a / (2 * p a) : ℝ) : ℂ) • (√(p a) : ℂ) • Ψ a + ((K * p a : ℝ) : ℂ) • (((K * √(p a))⁻¹ : ℝ) : ℂ) • G a) a ∧
    HasDerivAt (fun a => (((K * √(p a))⁻¹ : ℝ) : ℂ) • G a) (-(((p₁ a / (2 * p a) : ℝ) : ℂ) • (((K * √(p a))⁻¹ : ℝ) : ℂ) • G a) - ((K * p a : ℝ) : ℂ) • (√(p a) : ℂ) • Ψ a - (2 : ℂ) • pull p h a ((√(p a) : ℂ) • Ψ a)) a := by
  have r0 : 0 < √(p a) := Real.sqrt_pos.mpr p0
  have s2 : √(p a) * √(p a) = p a := Real.mul_self_sqrt p0.le
  have dr : HasDerivAt (fun a => √(p a)) (p₁ a / (2 * √(p a))) a := dp.sqrt p0.ne'
  have di : HasDerivAt (fun a => (K * √(p a))⁻¹) (-(K * (p₁ a / (2 * √(p a)))) / (K * √(p a)) ^ 2) a := (dr.const_mul K).inv (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = √(p a) := ⟨_, rfl⟩
  constructor
  · refine (dr.ofReal_comp.smul (o.slope a ha)).congr_deriv ?_
    rw [← hr] at r0 s2 ⊢
    rw [add_comm, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← s2]
    congr 3
    · field_simp
    · field_simp
  · refine (di.ofReal_comp.smul (o.law a ha)).congr_deriv ?_
    rw [← hr] at r0 s2 ⊢
    rw [pull, ContinuousLinearMap.smul_apply, map_smul, smul_neg, smul_add, ← Complex.coe_smul (K ^ 2 * p a ^ 2), ← Complex.coe_smul (2 * K), ← Complex.coe_smul (p a)⁻¹]
    have kn : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
    have rn : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    match_scalars
    all_goals
      push_cast [← s2]
      field_simp

/-- The identity behind the two parts. Here `A` and `B` are the two halves, `g` is half the slope of `log p` and `q` stands for `K p`. -/
theorem split_up {t : ℂ} (g q : ℂ) (k : W →L[ℂ] W) (A B : W) :
    t • (1 / 2 : ℂ) • ((g • A + q • B) + Complex.I • (-(g • B) - q • A - (2 : ℂ) • k A)) + (Complex.I * q * t) • (1 / 2 : ℂ) • (A + Complex.I • B)
      = -(Complex.I • k (t • (1 / 2 : ℂ) • (A + Complex.I • B))) + t • (g • (1 : W →L[ℂ] W) - Complex.I • k) ((1 / 2 : ℂ) • (A - Complex.I • B)) := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_smul, map_add, map_sub]
  have i : Complex.I * Complex.I = -1 := Complex.I_mul_I
  match_scalars
  · linear_combination 0 * i
  · linear_combination (t * q / 2) * i
  · linear_combination 0 * i
  · linear_combination 0 * i

/-- The same for the contracting part. -/
theorem split_down {t : ℂ} (g q : ℂ) (k : W →L[ℂ] W) (A B : W) :
    t • (1 / 2 : ℂ) • ((g • A + q • B) - Complex.I • (-(g • B) - q • A - (2 : ℂ) • k A)) + (-(Complex.I * q * t)) • (1 / 2 : ℂ) • (A - Complex.I • B)
      = Complex.I • k (t • (1 / 2 : ℂ) • (A - Complex.I • B)) + t • (g • (1 : W →L[ℂ] W) + Complex.I • k) ((1 / 2 : ℂ) • (A + Complex.I • B)) := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_smul, map_add, map_sub]
  have i : Complex.I * Complex.I = -1 := Complex.I_mul_I
  match_scalars
  · linear_combination 0 * i
  · linear_combination (t * q / 2) * i
  · linear_combination 0 * i
  · linear_combination 0 * i

/-- **The two parts are a pair in the sense of `Branches`.** The expanding part goes on with the energy of its content, the contracting part with the opposite sign, and each passes a little into the other. -/
theorem parts {K : ℝ} (K0 : 0 < K) {p p₁ σ : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} {α β : ℝ} {Ψ G : ℝ → W} (o : Timeless K p h α β Ψ G) (p0 : ∀ a ∈ Icc α β, 0 < p a) (dp : ∀ a ∈ Icc α β, HasDerivAt p (p₁ a) a) (dσ : ∀ a ∈ Icc α β, HasDerivAt σ (p a) a) :
    Pair K σ (pull p h) (into p p₁ h) (back p p₁ h) α β (growing K p σ Ψ G) (shrinking K p σ Ψ G) := by
  have f : growing K p σ Ψ G = fun a => turn (K * σ a) • (1 / 2 : ℂ) • ((√(p a) : ℂ) • Ψ a + Complex.I • (((K * √(p a))⁻¹ : ℝ) : ℂ) • G a) := by
    funext a
    rw [growing, mul_smul]
  have f' : shrinking K p σ Ψ G = fun a => turn (K * -σ a) • (1 / 2 : ℂ) • ((√(p a) : ℂ) • Ψ a - Complex.I • (((K * √(p a))⁻¹ : ℝ) : ℂ) • G a) := by
    funext a
    rw [shrinking, mul_smul]
  constructor
  · intro a ha
    obtain ⟨u, v⟩ := halves K0 o ha (p0 a ha) (dp a ha)
    have t : HasDerivAt (fun a => turn (K * σ a)) (p a • (Complex.I * K * turn (K * σ a))) a := HasDerivAt.scomp (g₁ := fun x : ℝ => turn (K * x)) a (Anyroom.turn_moves K (σ a)) (dσ a ha)
    have all := t.smul ((u.add (v.const_smul Complex.I)).const_smul (1 / 2 : ℂ))
    have e : turn (K * (2 * σ a)) * turn (K * -σ a) = turn (K * σ a) := by
      rw [← turn_add]
      congr 1
      ring
    rw [f, f']
    refine HasDerivAt.congr_deriv all ?_
    have c := split_up (t := turn (K * σ a)) ((p₁ a / (2 * p a) : ℝ) : ℂ) ((K * p a : ℝ) : ℂ) (pull p h a) ((√(p a) : ℂ) • Ψ a) ((((K * √(p a))⁻¹ : ℝ) : ℂ) • G a)
    beta_reduce
    rw [map_smul (into p p₁ h a), smul_smul (turn _) (turn _), e, into, ← Complex.coe_smul (p₁ a / (2 * p a)), ← c]
    congr 2
    rw [Complex.real_smul]
    push_cast
    ring
  · intro a ha
    obtain ⟨u, v⟩ := halves K0 o ha (p0 a ha) (dp a ha)
    have t : HasDerivAt (fun a => turn (K * -σ a)) ((-p a) • (Complex.I * K * turn (K * -σ a))) a := HasDerivAt.scomp (g₁ := fun x : ℝ => turn (K * x)) a (Anyroom.turn_moves K (-σ a)) (dσ a ha).neg
    have all := t.smul ((u.sub (v.const_smul Complex.I)).const_smul (1 / 2 : ℂ))
    have e : turn (K * (-(2 * σ a))) * turn (K * σ a) = turn (K * -σ a) := by
      rw [← turn_add]
      congr 1
      ring
    rw [f, f']
    refine HasDerivAt.congr_deriv all ?_
    have c := split_down (t := turn (K * -σ a)) ((p₁ a / (2 * p a) : ℝ) : ℂ) ((K * p a : ℝ) : ℂ) (pull p h a) ((√(p a) : ℂ) • Ψ a) ((((K * √(p a))⁻¹ : ℝ) : ℂ) • G a)
    beta_reduce
    rw [map_smul (back p p₁ h a), smul_smul (turn _) (turn _), e, back, ← Complex.coe_smul (p₁ a / (2 * p a)), ← c]
    congr 2
    rw [Complex.real_smul]
    push_cast
    ring

#print axioms sum_is
#print axioms halves
#print axioms split_up
#print axioms split_down
#print axioms parts
end Onesize
