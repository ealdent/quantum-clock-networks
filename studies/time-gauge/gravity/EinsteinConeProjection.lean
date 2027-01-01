import EinsteinConeNeighborhood

/-! # Passage to the prescribed orthogonal polarization pair

Projection weakly decreases the norm. Even if all three projected tensors
are shorter than the originals, at least one of the eight canonical
channels carries one eighth of their squared vertex.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open TorusSpace LatticeTT EinsteinVertex Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1800000

private theorem proj_bound {p : LatticeTT.Lattice} {A : Tensor ℝ} (hp : p ≠ 0)
    (hs : Sym A) (hu : pair A A = 2) : pair (projectTT p A) (projectTT p A) ≤ 2 := by
  have pos (B : Tensor ℝ) : 0 ≤ pair B B :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have he := test_project (projected hp hs) A
  have hx := pos (A - projectTT p A)
  rw [pair_sub,pair_comm _ A,pair_sub,pair_comm (A - _) (projectTT p A),pair_sub,
    pair_comm A (projectTT p A)] at hx
  linarith

private theorem one_slot {p : LatticeTT.Lattice} {A : Tensor ℝ} (hp : p ≠ 0)
    (ha : TT p A) (hu : pair A A ≤ 2) (B C : Tensor R) :
    ∃ i : Fin 2, vertex (tensor p A (Real.pi/2)) B C ^ 2 ≤
      2 * vertex (tensor p (pol p i) (Real.pi/2)) B C ^ 2 := by
  let x := pair (pol p 0) A / 2
  let y := pair (pol p 1) A / 2
  let u := vertex (tensor p (pol p 0) (Real.pi/2)) B C
  let v := vertex (tensor p (pol p 1) (Real.pi/2)) B C
  have unit : x^2 + y^2 ≤ 1 := by
    have e := pol_parseval hp ha A
    rw [Fin.sum_univ_two] at e
    unfold x y
    linarith
  have bound : vertex (tensor p A (Real.pi/2)) B C ^ 2 ≤ u^2 + v^2 := by
    rw [wave_expand hp ha,vertex_add,vertex_linear,vertex_linear]
    change (x*u+y*v)^2 ≤ _
    calc
      _ ≤ (x*u+y*v)^2 + (x*v-y*u)^2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (x^2+y^2)*(u^2+v^2) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) unit
  by_contra! e
  unfold u v at bound
  linarith [e 0,e 1]

theorem channel_exists {p q : LatticeTT.Lattice} (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : p+q ≠ 0) :
    ∃ i j k : Fin 2, (projectedAngular p q / 4)^2 ≤
      8 * vertex (tensor p (pol p i) (Real.pi/2)) (tensor q (pol q j) (Real.pi/2))
        (tensor (-(p+q)) (pol (-(p+q)) k) (Real.pi/2)) ^ 2 := by
  let r := -(p+q)
  have hr : r ≠ 0 := neg_ne_zero.mpr hd
  let P := projectTT p A₁
  let Q := projectTT q A₂
  let T := projectTT r A₃
  let c := Real.pi/2
  obtain ⟨i,hi⟩ := one_slot hp (projected hp (tt₁ 1).1)
    (proj_bound hp (tt₁ 1).1 norm₁) (tensor q Q c) (tensor r T c)
  obtain ⟨j,hj⟩ := one_slot hq (projected hq (tt₂ 1).1)
    (proj_bound hq (tt₂ 1).1 norm₂) (tensor r T c) (tensor p (pol p i) c)
  obtain ⟨k,hk⟩ := one_slot hr (projected hr (tt₃ 1).1)
    (proj_bound hr (tt₃ 1).1 norm₃) (tensor p (pol p i) c) (tensor q (pol q j) c)
  have angular_eq : vertex (tensor p P c) (tensor q Q c) (tensor r T c) =
      -(projectedAngular p q / 4) := by
    unfold c
    rw [vertex_closed (add_neg_cancel _) hp hq hr,Real.sin_add_pi_div_two,
      add_halves,Real.cos_pi]
    change projectedAngular p q * (-1 / 4) = _
    ring
  rw [vertex_cycle (tensor p (pol p i) _),angular_eq,neg_sq] at hi
  rw [vertex_cycle (tensor q (pol q j) _)] at hj
  rw [vertex_cycle (tensor r (pol r k) _)] at hk
  exact ⟨i,j,k,by linarith⟩

#print axioms channel_exists

end ADM.Quantum.HJ.TensorCubic.Shell
