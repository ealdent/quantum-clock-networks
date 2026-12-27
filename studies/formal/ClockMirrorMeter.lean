import Formal.ClockRealSector

/-!
Every measurement with real effects in the physical record basis
places all normalized outcomes of the equal mixture in the same
mirror sector. This includes all diagonal readouts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate

def symmetricRead (P : Meter n (Basis n q)) (c : ZMod n → ℝ) (t : ZMod n) :
    Twin (Basis n q) := fun x y => c t * mix (1/2) (P.post t (joint false n q))
      (P.post t (joint true n q)) x y
def Mirrored (e : (n:ZMod q) ≠ 0) (D : Twin (Basis n q)) :=
  ∃ a d z, D = mirror (rest n q) (windings e) a d z

variable (P : Meter n (Basis n q)) (e : (n:ZMod q) ≠ 0) (t : ZMod n)
variable (p : P.RealEffects)

include p
theorem diagonal_real (u : Wave n q) :
    P.effect t (fun x => conj (u x)) (fun x => conj (u x)) = P.effect t u u := by
  rw [p t u u,P.adjoint]

include e
theorem cross_real :
    P.effect t (rest n q) (travel true n q) = conj (P.effect t (rest n q) (travel false n q)) := by
  rw [← p]
  have h : (fun x => conj (rest n q x)) = rest n q := funext fun x => real_rest x e
  have k : (fun x => conj (travel false n q x)) = travel true n q :=
    funext fun x => (reverse_travel false x e).symm
  rw [h,k]

theorem mirror_image (c : ZMod n → ℝ) : Mirrored e (symmetricRead P c t) := by
  let g := rest n q
  let h := travel false n q
  let r := travel true n q
  have same : P.effect t r r = P.effect t h h := by
    have k : r = (fun x => conj (h x)) := funext fun x => reverse_travel false x e
    rw [k,diagonal_real P t p]
  have eq : P.effect t g r = conj (P.effect t g h) := cross_real P e t p
  refine ⟨↑(c t)*P.effect t h h/4,↑(c t)*P.effect t g g/4,↑(c t)*P.effect t g h/4,?_⟩
  funext x y
  change ↑(c t)*mix (1/2) (P.post t (share g h)) (P.post t (share g r)) x y =
    branch g h _ _ _ x y + branch g r _ _ _ x y
  rw [mix,P.shared,P.shared,← P.adjoint t g r,← P.adjoint t g h,same,eq]
  simp only [branch,map_div₀,map_mul,map_ofNat,starRingEnd_self_apply,
    Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

omit p in
theorem reader_not_real : ¬ (reader e).RealEffects := by
  intro a
  have d := cross_real _ e 1 a
  rw [paired_read,paired_read,map_div₀,map_natCast,map_mul,real_half,
    ← phase_conj,Bool.not_false] at d
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hh : half ≠ 0 := by
    intro z
    have k := half_norm
    rw [z] at k; norm_num at k
  exact phase_diff (mul_left_cancel₀ hh ((div_left_inj' hn).mp d))

end ClockNetwork.Resonance
