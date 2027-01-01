import JetWardLocal

/-! # The transpose of the variation preserves finite, disjoint lapse slots -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1090000

variable {ι : Type} [DecidableEq ι] {S T U : Finset ι} {a b : (ι → R) → L}

/-- Test the variation against a second local family with disjoint labels.
Weights are arbitrary local densities, so integrating by parts can
differentiate any of the original lapse slots. -/
def Transpose (S : Finset ι) (a : (ι → R) → L) : Prop :=
  ∀ ⦃U : Finset ι⦄ ⦃w : (ι → R) → L⦄, Local U w → Disjoint S U →
    ∃ p : (ι → R) → J → L, (∀ j, Local (S ∪ U) (fun f => p f j)) ∧
      ∀ (f : ι → R) (z : Q) (v : Fields J),
        avg (region.read z (w f) * region.velocity z (a f) v) =
          pairing (region.atPoint z (p f)) (project region.flip v)

theorem Transpose.fixed (h : ∀ f (z : Q) v, region.velocity z (a f) v = 0) :
    Transpose S a := by
  intro U w _ _
  refine ⟨fun _ _ => 0,fun _ => .zero _,?_⟩
  intro f z v
  simp only [h,mul_zero,map_zero,pairing_def,Region.atPoint,zero_mul,Finset.sum_const_zero]

theorem Transpose.coord (j : J) :
    Transpose (∅ : Finset ι) (fun _ => region.coordinateField j) := by
  intro U w hw _
  refine ⟨fun f l => if l = j then w f else 0,?_,?_⟩
  · intro l
    rw [Finset.empty_union]
    by_cases e : l = j
    · simp only [if_pos e]
      exact hw
    · simp only [if_neg e]
      exact .zero _
  · intro f z v
    rw [Region.velocity_coord,pairing_def,Finset.sum_eq_single j]
    · simp only [Region.atPoint,if_true]
    · intro i _ h
      simp only [Region.atPoint,if_neg h,map_zero,zero_mul]
    · simp

theorem Transpose.add (ha : Transpose S a) (hb : Transpose S b) :
    Transpose S (fun f => a f + b f) := by
  intro U w hw hd
  obtain ⟨p,hp,ep⟩ := ha hw hd
  obtain ⟨q,hq,eq⟩ := hb hw hd
  refine ⟨fun f j => p f j + q f j,fun j => (hp j).add (hq j),?_⟩
  intro f z v
  rw [Region.velocity_add,mul_add,map_add,ep,eq]
  simp only [pairing_def,Region.atPoint,map_add,add_mul,Finset.sum_add_distrib]

theorem Transpose.neg (ha : Transpose S a) : Transpose S (fun f => -a f) := by
  intro U w hw hd
  obtain ⟨p,hp,ep⟩ := ha hw.neg hd
  refine ⟨p,hp,?_⟩
  intro f z v
  have e : region.velocity z (-a f) v = -region.velocity z (a f) v := by
    apply region.unique
    exact (region.jet z (a f) v).neg
  erw [e,← ep,map_neg (region.read z),neg_mul,mul_neg]

theorem Transpose.deriv (ha : Transpose S a) (i : Fin 3) :
    Transpose S (fun f => region.space.d i (a f)) := by
  intro U w hw hd
  obtain ⟨p,hp,ep⟩ := ha (Local.deriv i hw).neg hd
  refine ⟨p,hp,?_⟩
  intro f z v
  erw [Region.velocity_space,← ep,map_neg (region.read z),Region.read_space,neg_mul,map_neg]
  have h := stokes i (region.read z (w f) * region.velocity z (a f) v)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add] at h
  rw [mul_comm (chart.d i _)]
  exact eq_neg_of_add_eq_zero_left h

#print axioms Transpose.fixed
#print axioms Transpose.coord
#print axioms Transpose.add
#print axioms Transpose.neg
#print axioms Transpose.deriv
end ADM.Quantum.JetWard
