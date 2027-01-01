import JetWardTranspose

/-! # Product rule and inverse roots in the fixed coefficients -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1090000

variable {ι : Type} [DecidableEq ι] {S T U : Finset ι} {a b : (ι → R) → L}

theorem Transpose.mul (ha : Transpose S a) (hb : Transpose T b)
    (la : Local S a) (lb : Local T b) (hd : Disjoint S T) :
    Transpose (S ∪ T) (fun f => a f * b f) := by
  intro U w hw h
  obtain ⟨hs,ht⟩ := Finset.disjoint_union_left.mp h
  obtain ⟨p,hp,ep⟩ := ha (lb.mul hw ht) (Finset.disjoint_union_right.mpr ⟨hd,hs⟩)
  obtain ⟨q,hq,eq⟩ := hb (la.mul hw hs) (Finset.disjoint_union_right.mpr ⟨hd.symm,ht⟩)
  refine ⟨fun f j => p f j + q f j,?_,?_⟩
  · intro j
    rw [← Finset.union_assoc,Finset.union_comm T S] at hq
    rw [← Finset.union_assoc] at hp
    exact (hp j).add (hq j)
  intro f z v
  have ew : region.read z (w f) * region.velocity z (a f * b f) v =
        region.read z (b f * w f) * region.velocity z (a f) v +
        region.read z (a f * w f) * region.velocity z (b f) v := by
    rw [Region.velocity_mul,map_mul,map_mul]
    ring
  rw [ew,map_add,ep,eq]
  simp only [pairing_def,Region.atPoint,map_add,add_mul,Finset.sum_add_distrib]

theorem Transpose.root {x : L} (h : ∀ z y, 0 < eval y (region.read z x))
    (hx : Transpose (∅ : Finset ι) (fun _ => x)) :
    Transpose (∅ : Finset ι) (fun _ => region.invRoot x h) := by
  intro U w hw hd
  obtain ⟨p,hp,ep⟩ := hx (hw.mul_right ((-1/2:ℝ) • (region.invRoot x h)^3)) hd
  refine ⟨p,hp,?_⟩
  intro f z v
  erw [← ep,Region.velocity_root,map_mul (region.read z),map_smul (region.read z),
    map_pow (region.read z),mul_assoc]

theorem Transpose.of_expr (t : Wheeler.Density J) (h : ∀ z : Q, Wheeler.Density.Valid z.val t) :
    Transpose (∅ : Finset ι) (fun _ => region.realize t h) := by
  induction t with
  | coeff c => exact .fixed fun _ _ _ => region.velocity_const _ _ c
  | coord i => exact .coord i
  | plus x y hx hy =>
    have e : region.realize (.plus x y) h = region.realize x (fun z => (h z).1) +
        region.realize y (fun z => (h z).2) := by
      apply region.extForm
      intro z
      rw [map_add]
      rfl
    rw [e]
    exact (hx (fun z => (h z).1)).add (hy (fun z => (h z).2))
  | times x y hx hy =>
    have e : region.realize (.times x y) h = region.realize x (fun z => (h z).1) *
        region.realize y (fun z => (h z).2) := by
      apply region.extForm
      intro z
      rw [map_mul]
      rfl
    rw [e]
    have q := (hx (fun z => (h z).1)).mul (hy (fun z => (h z).2)) (.const _) (.const _)
      (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at q
    exact q
  | spatial i x hx =>
    have e : region.realize (.spatial i x) h = region.space.d i (region.realize x h) := by
      apply region.extForm
      intro z
      rw [Region.read_space]
      rfl
    rw [e]
    exact (hx h).deriv i
  | invSqrt x hx =>
    let y := region.realize x (fun z => (h z).1)
    have hp : ∀ z p, 0 < eval p (region.read z y) := fun z => (h z).2
    have e : region.realize (.invSqrt x) h = region.invRoot y hp := by
      apply region.extForm
      intro z
      rw [Region.read_root]
      rfl
    rw [e]
    exact (hx (fun z => (h z).1)).root hp

theorem Transpose.const (x : L) : Transpose (∅ : Finset ι) (fun _ => x) := by
  have e : region.realize (region.expr x) (region.valid_expr x) = x :=
    region.extForm (region.expr_eval x)
  have q := Transpose.of_expr (ι := ι) (region.expr x) (region.valid_expr x)
  rwa [e] at q

#print axioms Transpose.mul
#print axioms Transpose.root
#print axioms Transpose.of_expr
#print axioms Transpose.const
end ADM.Quantum.JetWard
