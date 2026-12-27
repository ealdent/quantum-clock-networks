import Frontiers.clock_record_time.extensions.Sector

/-!
Clock coordinate c and material coordinate i match in the allowed sector.
r is an untouched reference coordinate. The branch e may encode any extra
output and purification indices in addition to the report and c.
-/
namespace PairedTest
open Finset SectorTest
noncomputable section

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype E]

def d (I : Type*) [Fintype I] : ℝ := Fintype.card I

def z (I : Type*) [Fintype I] : ℝ := (Real.sqrt (d I))⁻¹

def matchSet (c : I) : Finset (I × I) := univ.filter fun ir => ir.1 = c

def target (w : J → I → ℂ) (j : J) (ir : I × I) : ℂ :=
  if ir.1 = ir.2 then (z I : ℂ) * w j ir.1 else 0

def Flat (w : J → I → ℂ) : Prop := ∀ j i, ‖w j i‖ = 1

omit [DecidableEq I] in
theorem dpos [Nonempty I] : 0 < d I := by
  unfold d
  positivity

omit [DecidableEq I] in
theorem zpos [Nonempty I] : 0 < z I := by
  have := dpos (I := I)
  unfold z
  positivity

omit [DecidableEq I] in
theorem dsq [Nonempty I] : d I * z I ^ 2 = 1 := by
  rw [z, inv_pow, Real.sq_sqrt (dpos (I := I)).le, mul_inv_cancel₀ dpos.ne']

omit [DecidableEq I] in
theorem scaled [Nonempty I] : z I ^ 2 = 1 / d I := by
  rw [z, inv_pow, Real.sq_sqrt (dpos (I := I)).le, one_div]

omit [DecidableEq I] in
theorem baseline [Nonempty I] : 1 / d I ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 1 ≤ d I := by
    unfold d
    exact_mod_cast Fintype.card_pos (α := I)
  exact ⟨div_nonneg zero_le_one dpos.le,(div_le_iff₀ dpos).mpr (by simpa using h)⟩

theorem target_mass [Nonempty I] {w : J → I → ℂ} (flat : Flat w) (j : J) (i r : I) :
    ‖target w j (i,r)‖^2 = if i = r then z I ^ 2 else 0 := by
  by_cases h : i = r <;> simp [target, h, flat j, Complex.norm_real, abs_of_pos zpos]

theorem balanced [Nonempty I] {w : J → I → ℂ} (flat : Flat w) (j : J) (c : I) :
    weight (matchSet c) (target w j) = 1 / d I := by
  rw [weight, matchSet, sum_filter, Fintype.sum_prod_type]
  simp [target_mass flat, scaled]

theorem unit_target [Nonempty I] {w : J → I → ℂ} (flat : Flat w) (j : J) :
    weight univ (target w j) = 1 := by
  simp [weight, Fintype.sum_prod_type, target_mass flat]
  exact dsq

def survival (c : E → I) (x : E → I × I → ℂ) : ℝ :=
  keeps (fun e => matchSet (c e)) x

def score (w : J → I → ℂ) (j : E → J) (x : E → I × I → ℂ) : ℝ :=
  pass (fun e => target w (j e)) x

def UnitOutput (x : E → I × I → ℂ) : Prop := keeps (fun _ => univ) x = 1

theorem survival_mem (c : E → I) {x : E → I × I → ℂ} (norm : UnitOutput x) :
    survival c x ∈ Set.Icc (0 : ℝ) 1 := by
  let S (e : E) := matchSet (c e)
  have pos (R : E → Finset (I × I)) : 0 ≤ keeps R x :=
    sum_nonneg fun _ _ => weight_nonneg _ _
  refine ⟨pos S, ?_⟩
  have h := mass_split S x
  rw [show keeps _ x = 1 from norm] at h
  change keeps S x ≤ 1
  linarith [pos (fun e => (S e)ᶜ)]

theorem score_le [Nonempty I] {w : J → I → ℂ} (flat : Flat w) (j : E → J) (c : E → I)
    {x : E → I × I → ℂ} (norm : UnitOutput x) :
    score w j x ≤ bound (1 / d I) (survival c x) :=
  tradeoff _ _ _ norm (fun e => unit_target flat (j e)) (fun e => balanced flat (j e) (c e))

theorem survival_le [Nonempty I] {w : J → I → ℂ} (flat : Flat w) (j : E → J) (c : E → I)
    {x : E → I × I → ℂ} (norm : UnitOutput x) {F : ℝ}
    (base : 1 / d I ≤ F) (requested : F ≤ score w j x) :
    survival c x ≤ bound (1 / d I) F :=
  inverse baseline.1 baseline.2 base (survival_mem c norm).1 (survival_mem c norm).2
    (requested.trans (score_le flat j c norm))

theorem perfect [Nonempty I] {w : J → I → ℂ} (flat : Flat w) (j : E → J) (c : E → I)
    {x : E → I × I → ℂ} (norm : UnitOutput x) (full : score w j x = 1) :
    survival c x = 1 / d I :=
  exact_requires baseline.1 baseline.2 (survival_mem c norm).1 (survival_mem c norm).2
    (full.ge.trans (score_le flat j c norm))

theorem preservation [Nonempty I] {w : J → I → ℂ} (flat : Flat w) (j : E → J) (c : E → I)
    {x : E → I × I → ℂ} (norm : UnitOutput x) (safe : survival c x = 1) :
    score w j x ≤ 1 / d I := by
  have h := score_le flat j c norm
  simpa [safe, bound, Real.sq_sqrt (dpos (I := I)).le] using h

end
end PairedTest
