import Source

/- Matter whose own equation of motion is what Einstein's equations need, and
   the other way around. -/
namespace Energy
open Finset Table Bend Curve Timeless Source
open Light hiding ray

section any
variable {K B ι : Type*} [Field K] [CommRing B] [Algebra K B] [Fintype ι] [DecidableEq ι] [CharZero K]
  {η : ι → K} {p : ι → Derivation K B B} {l : ι → ι → Derivation K B B} {r : ι → ι → ι → ι → B}

/-- Matter described by one number φ at each event, with energy u at rest. The
    number does not depend on the direction and speed of the clocks. The
    numbers u and u' depend on the event through φ, and u' is the rate at
    which u changes with φ. -/
structure Matter (p : ι → Derivation K B B) (l : ι → ι → Derivation K B B) (φ u u' : B) : Prop where
  still : ∀ i j, l i j φ = 0
  slope : ∀ a, p a u = u' * p a φ

/-- The change of φ in all directions together. The equation of motion is
    `box = - u'`. -/
def box (η : ι → K) (p : ι → Derivation K B B) (φ : B) : B := ∑ b, sg B η b * p b (p b φ)

/-- The energy and the momentum of this matter, and their flow. -/
def flow (η : ι → K) (p : ι → Derivation K B B) (φ u : B) (a b : ι) : B :=
  p a φ * p b φ - algebraMap K B (d η a b) * (algebraMap K B 2⁻¹ * ∑ c, sg B η c * (p c φ * p c φ) - u)

omit [Fintype ι] [CharZero K] in
theorem d_symm (a b : ι) : d η a b = d η b a := by
  by_cases h : a = b
  · rw [h]
  · rw [d_ne h, d_ne (Ne.symm h)]

omit [CharZero K] in
theorem flow_symm (φ u : B) (a b : ι) : flow η p φ u a b = flow η p φ u b a := by
  unfold flow; rw [d_symm a b]; ring

/-- **What this matter gains or loses.** Its energy and momentum are conserved
    as far as φ obeys its equation of motion. This holds in every
    spacetime. -/
theorem balance (C : Curved η p l r) {φ u u' : B} (M : Matter p l φ u u') (a : ι) :
    ∑ b, sg B η b * p b (flow η p φ u a b) = p a φ * (box η p φ + u') := by
  have swap : ∀ b, p b (p a φ) = p a (p b φ) := fun b => by
    have h := DFunLike.congr_fun (C.bend b a) φ
    rw [com_apply, mix_apply] at h
    simp only [M.still, mul_zero, sum_const_zero] at h
    exact sub_eq_zero.mp h
  have half := two (K := K) (B := B)
  let E : B := algebraMap K B 2⁻¹ * ∑ c, sg B η c * (p c φ * p c φ) - u
  have hE : p a E = ∑ b, sg B η b * (p b φ * p a (p b φ)) - u' * p a φ := by
    simp only [E]
    rw [map_sub, M.slope, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, map_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [Derivation.leibniz, Curve.still, smul_zero, add_zero, Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination (sg B η c * (p c φ * p a (p c φ))) * half
  have one : ∀ b, sg B η b * p b (flow η p φ u a b) =
      sg B η b * (p b φ * p a (p b φ)) + p a φ * (sg B η b * p b (p b φ)) - sg B η b * (algebraMap K B (d η a b) * p b E) :=
    fun b => by
      show sg B η b * p b (p a φ * p b φ - algebraMap K B (d η a b) * E) = _
      rw [map_sub, Derivation.leibniz, Derivation.leibniz, Derivation.map_algebraMap, swap]
      simp only [smul_eq_mul]; ring
  have pick : ∑ b, sg B η b * (algebraMap K B (d η a b) * p b E) = p a E := by
    rw [sum_eq_single a (fun b _ h => by rw [d_ne (Ne.symm h), map_zero]; ring) (by simp), d_self]
    show sg B η a * (sg B η a * _) = _
    linear_combination p a E * C.clocks.sg_sq a
  simp only [one, sum_sub_distrib, sum_add_distrib]
  rw [pick, hE, ← mul_sum]
  unfold box; ring

/-- **Einstein's equations move matter.** If Einstein's numbers, with a
    cosmological term, are those of the matter, then φ obeys its equation of
    motion wherever it changes. -/
theorem moved (C : Curved η p l r) {φ u u' : B} (M : Matter p l φ u u') {κ : K} (κ0 : κ ≠ 0) {c : B} (hc : ∀ i, p i c = 0)
    (E : ∀ a b, einstein η r a b + c * algebraMap K B (d η a b) = algebraMap K B κ * flow η p φ u a b) (a : ι) :
    p a φ * (box η p φ + u') = 0 := by
  have h : algebraMap K B κ * (p a φ * (box η p φ + u')) = 0 := by
    rw [← balance C M a, mul_sum, ← C.conserved a]
    refine sum_congr rfl fun b _ => ?_
    have e : p b (algebraMap K B κ * flow η p φ u a b) = p b (einstein η r a b) := by
      rw [← E a b, map_add, Derivation.leibniz, Derivation.map_algebraMap, hc]; simp
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul] at e
    linear_combination sg B η b * e
  have i : algebraMap K B κ⁻¹ * algebraMap K B κ = 1 := by rw [← map_mul, inv_mul_cancel₀ κ0, map_one]
  linear_combination algebraMap K B κ⁻¹ * h - (p a φ * (box η p φ + u')) * i

end any

variable {B : Type*} [CommRing B] [Algebra ℂ B]
  {p : Fin 4 → Derivation ℂ B B} {l : Fin 4 → Fin 4 → Derivation ℂ B B} {r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → B}

/-- **Matter gives Einstein's equations.** If φ obeys its equation of motion
    and light is focused in proportion to the energy of φ that it meets,
    Einstein's equations hold in all directions, up to a cosmological
    constant. -/
theorem einstein_holds (C : Curved signs p l r) {φ u u' : B} (M : Matter p l φ u u') (motion : box signs p φ + u' = 0) (κ : ℂ)
    (light : ∀ v : Fin 4 → ℝ, form v v = 0 →
      beam (ricci signs r) v = beam (fun a b => algebraMap ℂ B κ * flow signs p φ u a b) v) :
    ∃ c : B, (∀ i, p i c = 0) ∧ ∀ a b,
      einstein signs r a b + c * algebraMap ℂ B (d signs a b) = algebraMap ℂ B κ * flow signs p φ u a b :=
  matter C (fun a b => by rw [flow_symm]) (fun a => by
    have : ∀ b, sg B signs b * p b (algebraMap ℂ B κ * flow signs p φ u a b) =
        algebraMap ℂ B κ * (sg B signs b * p b (flow signs p φ u a b)) := fun b => by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]; ring
    simp only [this, ← mul_sum]
    rw [balance C M, motion, mul_zero, mul_zero]) light

#print axioms balance
#print axioms moved
#print axioms einstein_holds
end Energy
