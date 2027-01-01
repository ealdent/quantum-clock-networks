import GravInsertionSpare

/-! # An exact interpolation lemma on finitely many cylinders, uniformly under scalar dilation -/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped ComplexConjugate Topology InnerProductSpace
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 248000
set_option synthInstance.maxSize 2380

def row (b : P) : P →ₗ[ℂ] ℂ := expect.comp (LinearMap.mul ℂ P b)

theorem row_apply (b p : P) : row b p = expect (b*p) := rfl

/-- Represent any linear prescription on a finite list by insertion in the
unit Gaussian. No linear independence hypothesis is needed. -/
theorem finite_dual (S : Finset P) (F : P →ₗ[ℂ] ℂ) :
    ∃ b : P, ∀ p ∈ S, row b p = F p := by
  classical
  let R : P →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun p => row p.val
  suffices (fun p : S => F p.val) ∈ LinearMap.range R by
    obtain ⟨b,hb⟩ := this
    refine ⟨b,fun p hp => ?_⟩
    rw [row_apply,mul_comm]
    exact congrFun hb ⟨p,hp⟩
  by_contra hn
  obtain ⟨L,hL,hR⟩ := Submodule.exists_le_ker_of_notMem hn
  let x : P := ∑ p : S, L (Pi.single p 1) • p.val
  have hx (G : P →ₗ[ℂ] ℂ) : G x = L (fun p : S => G p.val) := by
    have e : (fun p : S => G p.val) = ∑ p : S, G p.val • (Pi.single p 1 : S → ℂ) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [e,show x = ∑ p : S, L (Pi.single p 1) • p.val from rfl,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  have hz : x = 0 := by
    apply form_definite.mp
    rw [form_apply,← row_apply,hx]
    have ee : (fun p : S => row (adj x) p.val) = R (adj x) := by
      funext p
      rw [row_apply,mul_comm]
      rfl
    rw [ee]
    exact hR (LinearMap.mem_range_self R (adj x))
  exact hL ((hx F).symm.trans (by rw [hz,map_zero]))

theorem finite_orbit (p : P) :
    ∃ S : Finset P, ∀ F G : P →ₗ[ℂ] ℂ, (∀ b ∈ S, F b = G b) →
      ∀ a : ℝ, F (rescale a p) = G (rescale a p) := by
  classical
  induction p using polys_induction with
  | constant z => exact ⟨{lit z},fun _ _ h _ => h _ (Finset.mem_singleton_self _)⟩
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨s ∪ t,fun F G h a => ?_⟩
    rw [map_add,map_add,map_add,
      hs F G (fun b hb => h b (Finset.mem_union_left _ hb)),
      ht F G (fun b hb => h b (Finset.mem_union_right _ hb))]
  | step f p hp =>
    obtain ⟨S,hS⟩ := hp
    refine ⟨S.image (field f * ·),fun F G h a => ?_⟩
    have e := hS (F.comp (LinearMap.mul ℂ P (field f))) (G.comp (LinearMap.mul ℂ P (field f)))
      (fun b hb => h _ (Finset.mem_image_of_mem _ hb)) a
    change F (field f * rescale a p) = G (field f * rescale a p) at e
    rw [map_mul,rescale_field,smul_mul_assoc,map_smul,map_smul,e]

theorem orbit_dual (S : Finset P) (F : P →ₗ[ℂ] ℂ) :
    ∃ b : P, ∀ p ∈ S, ∀ a : ℝ, row b (rescale a p) = F (rescale a p) := by
  classical
  choose T hT using finite_orbit
  obtain ⟨b,hb⟩ := finite_dual (S.biUnion T) F
  exact ⟨b,fun p hp => hT p _ _ fun q hq => hb q (Finset.mem_biUnion.mpr ⟨p,hp,hq⟩)⟩

theorem coeff_rescale (p : P) (a : ℝ) (k : ℕ) :
    (poly (rescale a p)).coeff k = ((a:ℂ)^2)^k * (poly p).coeff k := by
  induction p using wick_induction generalizing k with
  | constant z =>
    rw [rescale_lit,poly_lit,coeff_C]
    split
    · next h => subst k; rw [pow_zero,one_mul]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add,map_add,map_add,coeff_add,coeff_add,hp,hq,mul_add]
  | scale c p hp =>
    rw [map_smul,map_smul,map_smul,coeff_smul,coeff_smul,hp,smul_eq_mul,smul_eq_mul,mul_left_comm]
  | step f p hp =>
    rw [map_mul,rescale_field,smul_mul_assoc,map_smul,poly_step,poly_step,d_rescale,map_smul,
      mul_smul_comm,coeff_smul,coeff_smul,smul_eq_mul,smul_eq_mul]
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul,coeff_X_mul,hp,pow_succ]; ring
#print axioms row_apply
#print axioms finite_dual
#print axioms finite_orbit
#print axioms orbit_dual
#print axioms coeff_rescale
end ADM.Quantum.HalfFock.Insertion
