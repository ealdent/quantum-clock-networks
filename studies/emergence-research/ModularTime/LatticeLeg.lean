import ModularTime.OccupiedCross

open Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
namespace Lattice

variable {n D m : ℕ}

abbrev Space (n D m : ℕ) := Amplitudes (ceiling n D m)

def place (n m : ℕ) (hd : 4 < D) (i : Bool × Fin (n+1)) : Fin (2*ceiling n D m+1) :=
  ⟨slot n D m i.1 i.2, by
    have p : slot n D m i.1 i.2 ∈ sites n D m :=
      mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have q := geometry hd _ p
    omega⟩

theorem count_legs (hn : 0 < n) (hd : 4 < D) (hm : 0 < m)
    {l l' : Space n D m}
    (off : ∀ i : Fin (2*ceiling n D m + 1), i.val ∉ sites n D m → l' i = l i) :
    ‖l'‖^2-‖l‖^2 = ∑ b, ∑ i, (‖l' (place n m hd (b,i))‖^2 -
      ‖l (place n m hd (b,i))‖^2) := by
  have u : Set.InjOn (place n m hd) (univ : Finset (Bool × Fin (n+1))) := by
    intro i _ j _ e
    exact slots_unique hn hd hm (congrArg Fin.val e)
  let w := fun i => ‖l' i‖^2-‖l i‖^2
  have id : ∑ i ∈ univ.image (place n m hd), w i = ∑ i, w i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have v : i.val ∉ sites n D m := by
      intro s
      obtain ⟨j,_,h⟩ := mem_image.mp s
      exact hi (mem_image.mpr ⟨j,mem_univ _,Fin.ext h⟩)
    simp [w,off i v]
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,←sum_sub_distrib]
  rw [sum_image u,Fintype.sum_prod_type] at id
  exact id.symm

def legWeight (n m : ℕ) (j : ℕ) := rate (((j-1:ℕ):ℝ)*mesh n m)

theorem read_weight (hn : 0 < n) (hm : 0 < m) (D : ℕ) (b : Bool) (i : ℕ) :
    legWeight n m (slot n D m b i) = rate (energy n D b i) := by
  have v := slot_energy hn hm D b i
  have q : 1 ≤ slot n D m b i := by unfold slot;omega
  rw [legWeight,Nat.cast_sub q,Nat.cast_one,sub_mul,one_mul,v,add_sub_cancel_right]

/-- The separate old and new squared weights in the physical basis. -/
structure Endpoints (n m : ℕ) (hd : 4 < D) (u : Chain n → ℂ)
    (z w : ℂ) (l l' : Space n D m) : Prop where
  src : ∀ b (i : Fin n), ‖l (place n m hd (b,i.castSucc))‖^2 =
    legWeight n m (slot n D m b i.val) * ‖u (b,i)‖^2
  dst : ∀ b (i : Fin n), ‖l' (place n m hd (b,i.succ))‖^2 =
    legWeight n m (slot n D m b (i.val+1)) * ‖u (b,i)‖^2
  last : ∀ b, ‖l (place n m hd (b,Fin.last n))‖^2 =
    legWeight n m (slot n D m b n) * ‖if b then w else z‖^2
  head : ∀ b, ‖l' (place n m hd (b,0))‖^2 =
    legWeight n m (slot n D m b 0) * ‖if b then second z w else first z w‖^2

theorem calibration (hn : 0 < n) (hm : 0 < m) {hd : 4 < D}
    {l l' : Space n D m} {u : Chain n → ℂ} {z w : ℂ}
    (off : ∀ i : Fin (2*ceiling n D m + 1), i.val ∉ sites n D m → l' i = l i)
    (p : Endpoints n m hd u z w l l') : ‖l'‖^2-‖l‖^2 = legChange D u z w := by
  have f (b : Bool) : (∑ i, (‖l' (place n m hd (b,i))‖^2-‖l (place n m hd (b,i))‖^2)) =
      (∑ i : Fin n, (rate (energy n D b (i.val+1)) - rate (energy n D b i.val)) *
        ‖u (b,i)‖^2) +
      rate (energy n D b 0)*‖if b then second z w else first z w‖^2 -
      rate (energy n D b n)*‖if b then w else z‖^2 := by
    rw [sum_sub_distrib,Fin.sum_univ_succ,Fin.sum_univ_castSucc
      (fun i => ‖l (place n m hd (b,i))‖^2)]
    simp only [p.src,p.dst,p.last,p.head,read_weight hn hm,sub_mul,sum_sub_distrib]
    ring
  obtain ⟨a,b,c,d⟩ := endpoints hn hd
  rw [count_legs hn hd hm off,Fintype.sum_bool,f,f,legChange,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [a,b,c,d,Bool.false_eq_true,↓reduceIte,residual]
  ring

end Lattice
end ModularTime.Comparison.Probing
end
