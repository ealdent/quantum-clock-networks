import JetWardLimitRegion

/-! # The alternating-pair argument on the part of the Gram space supported in a patch -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] [Fintype ι]

structure PatchWard (o : ι) (q : R) (B : Form ι) : Prop where
  symm : ∀ x y, B x y = B y x
  null : ∀ x, B x x = 0 → B x = 0
  skew : ∀ h x y, InPatch q x → InPatch q y →
    B ((slots o).action (fun _ => 1/2) h x) y +
    B x ((slots o).action (fun _ => 1/2) h y) = 0

namespace PatchWard
variable {o : ι} {B : Form ι} {q : R} (e : PatchWard o q B) {n : ℕ}
include e

theorem shorten (hk : (slots o).layer (n+1) ⊓ patch q ≤ LinearMap.ker B)
    (hw : 1 < (∑ _i : ι, (1/2 : ℝ)) + n) :
    (slots o).layer n ⊓ patch q ≤ LinearMap.ker B := by
  let w : ι → ℝ := fun _ => 1/2
  have eq (a : R) (ha : Trig a) x (hx : x ∈ (slots o).layer n ⊓ patch q) :
      B ((slots o).action w a x) = B ((slots o).line.rho ((∑ i, w i) + n) a x) := by
    have hp : InPatch q x := hx.2
    have h := LinearMap.mem_ker.mp (hk ⟨(slots o).error_mem w ha hx.1,hp.error o w n a⟩)
    rw [Slots.error_apply,map_sub,sub_eq_zero] at h
    exact h
  have l : (slots o).line.Ward ((slots o).layer n ⊓ patch q) ((∑ i, w i) + n) B := by
    refine ⟨fun u _ hx => ⟨(slots o).coefficient o u hx.1,InPatch.coef hx.2 o o u⟩,
      fun _ hx => ⟨(slots o).total_mem hx.1,InPatch.total hx.2 o⟩,?_⟩
    intro a ha x y hx hy
    rw [← eq a ha x hx,e.symm x,← eq a ha y hy,e.symm _ x]
    exact e.skew a x y hx.2 hy.2
  intro x hx
  exact LinearMap.mem_ker.mpr (e.null x (l.vanish hw hx hx))

theorem one (hcard : 2 ≤ Fintype.card ι)
    (hk : (slots o).layer n ⊓ patch q ≤ LinearMap.ker B) :
    (slots o).layer 1 ⊓ patch q ≤ LinearMap.ker B := by
  induction n with
  | zero => exact fun x hx => hk ⟨Slots.Level.base x,hx.2⟩
  | succ n ih =>
    cases n with
    | zero => exact hk
    | succ n =>
      apply ih (e.shorten hk ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h2 : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem transport {x : Tensor ι} (hx : InPatch q x) (hb : B x = 0) (h : R) :
    B ((slots o).action (fun _ => 1/2) h x) = 0 := by
  apply e.null
  simpa only [hb,LinearMap.zero_apply,add_zero] using
    e.skew h _ _ hx (hx.action o (fun _ => 1/2) h)

theorem slide_all (hcard : 2 ≤ Fintype.card ι)
    (hk : (slots o).layer n ≤ LinearMap.ker B) (i : ι) (u : R)
    {x : Tensor ι} (hx : InPatch q x) :
    B ((slots o).gap i u x) = 0 := by
  have base (v : R) (hv : Coord v) y (hy : InPatch q y) :
      B ((slots o).gap i v y) = 0 :=
    LinearMap.mem_ker.mp (e.one hcard (inf_le_left.trans hk)
      ⟨Slots.Level.jump i hv (Slots.Level.base y),hy.jump o i v⟩)
  have gain (a v : R) (hv : Coord v) : B ((slots o).gap i (a*d v) x) = 0 := by
    let w : ι → ℝ := fun _ => 1/2
    have hz := e.transport (hx.jump o i v) (base v hv _ hx) a
    have he : (slots o).action w a ((slots o).gap i v x) =
        (slots o).gap i v ((slots o).action w a x) + (slots o).gap i (a*d v) x := by
      rw [Slots.gap_apply,map_sub,Slots.action_m,Slots.action_m,
        Slots.gap_apply,Slots.gap_apply]
      abel
    rw [he,map_add,base v hv _ (hx.action o w a),zero_add] at hz
    exact hz
  have hu : u = (u*c)*d s + (-(u*s))*d c := by
    rw [ds,dc]
    have h : s^2+c^2=1 := circle 0
    calc
      u = u*(s^2+c^2) := by rw [h,mul_one]
      _ = _ := by ring
  rw [hu,Slots.gap_add,map_add,gain _ s .sin,gain _ c .cos,add_zero]

#print axioms shorten
#print axioms slide_all
end PatchWard
end ADM.Quantum.JetWard.Regulated
