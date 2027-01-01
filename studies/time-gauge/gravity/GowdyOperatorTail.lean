import GowdyOperatorCore
import GowdyOperatorFlip

/-!
# Exact high-frequency matrix elements on the common physical core
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

theorem odd_amplitude (A : Prescription) (w : Modes) (i : ℕ) (hi : w.val i = origin)
    (v : Sector) (hv : reflectAt i v = -v) :
    ⟪v,A.act w⟫_ℂ = (2 * (A.F i).pair) * ⟪v,flipAt i (gen w)⟫_ℂ := by
  have h := (A.term_sum w).hasSum.mapL (innerSL ℂ v)
  change HasSum (fun j => ⟪v,A.term w j⟫_ℂ) ⟪v,A.act w⟫_ℂ at h
  rw [←h.tsum_eq,tsum_eq_single i]
  · rw [Prescription.term,vacant_action _ _ _ _ hi,inner_add_right,inner_smul_right,
      inner_smul_right,odd_even hv (reflect_gen _ _ hi),mul_zero,zero_add,swap_gen _ _ hi]
  · intro j hj
    exact odd_even hv (reflect_other w i j hi hj.symm _)

structure EmptyAt (x : test) (i : ℕ) : Prop where
  even : reflectAt i x.val.val = x.val.val
  odd : reflectAt i (flipAt i x.val.val) = -flipAt i x.val.val
  coefficient : ∀ (A : Prescription) (v : fixed), reflectAt i v.val = -v.val →
    ⟪v,A.evaluate x⟫_ℂ = (2 * (A.F i).pair) * ⟪v.val,flipAt i x.val.val⟫_ℂ

theorem packet_empty (w : Modes) (i : ℕ) (hi : w.val i = origin) : EmptyAt (packet w) i := by
  have hr (v : Sector) : reflectAt i (average v) = average (reflectAt i v) :=
    commute_average _ (fun θ => rotate_reflect θ i) v
  have hf (v : Sector) : flipAt i (average v) = average (flipAt i v) :=
    commute_average _ (fun θ => rotate_flip θ i) v
  constructor
  · change reflectAt i (average (gen w)) = _
    rw [hr,reflect_gen w i hi]
    rfl
  · change reflectAt i (flipAt i (average (gen w))) = -flipAt i (average (gen w))
    rw [hf,hr,swap_gen w i hi,reflect_burst,average_neg]
  · intro A v hv
    rw [A.evaluate_packet]
    change ⟪v,projected (A.act w)⟫_ℂ =
      (2 * (A.F i).pair) * ⟪v.val,flipAt i (average (gen w))⟫_ℂ
    rw [inner_projected,odd_amplitude A w i hi v.val hv,hf]
    have h := inner_projected v (flipAt i (gen w))
    change ⟪v.val,average (flipAt i (gen w))⟫_ℂ = _ at h
    rw [h]
    ring

theorem empty_zero (i : ℕ) : EmptyAt 0 i := by
  constructor
  · exact map_zero (reflectAt i)
  · change reflectAt i (flipAt i 0) = -flipAt i 0
    rw [map_zero,map_zero,neg_zero]
  · intro A v _
    change ⟪v,A.evaluate 0⟫_ℂ = _ * ⟪v.val,flipAt i 0⟫_ℂ
    rw [map_zero,map_zero,inner_zero_right,inner_zero_right,mul_zero]

theorem EmptyAt.add {x y : test} {i : ℕ} (hx : EmptyAt x i) (hy : EmptyAt y i) :
    EmptyAt (x+y) i := by
  constructor
  · change reflectAt i (x.val.val + y.val.val) = x.val.val + y.val.val
    rw [map_add,hx.even,hy.even]
  · change reflectAt i (flipAt i (x.val.val + y.val.val)) =
      -flipAt i (x.val.val + y.val.val)
    rw [map_add,map_add,hx.odd,hy.odd,neg_add]
  · intro A v hv
    change ⟪v,A.evaluate (x+y)⟫_ℂ = _ * ⟪v.val,flipAt i (x.val.val + y.val.val)⟫_ℂ
    rw [map_add,map_add,inner_add_right,inner_add_right,hx.coefficient A v hv,hy.coefficient A v hv,
      mul_add]

theorem EmptyAt.smul {x : test} {i : ℕ} (hx : EmptyAt x i) (c : ℂ) : EmptyAt (c • x) i := by
  constructor
  · change reflectAt i (c • x.val.val) = c • x.val.val
    rw [map_smul,hx.even]
  · change reflectAt i (flipAt i (c • x.val.val)) = -flipAt i (c • x.val.val)
    rw [map_smul,map_smul,hx.odd,smul_neg]
  · intro A v hv
    change ⟪v,A.evaluate (c • x)⟫_ℂ = _ * ⟪v.val,flipAt i (c • x.val.val)⟫_ℂ
    rw [map_smul,map_smul,inner_smul_right,inner_smul_right,hx.coefficient A v hv]
    ring

theorem empty_tail (x : test) : ∀ᶠ i in atTop, EmptyAt x i := by
  refine test_induction (P := fun z => ∀ᶠ i in atTop, EmptyAt z i) x
    (fun w => ?_) (Eventually.of_forall empty_zero) ?_ ?_
  · obtain ⟨N,hN⟩ := w.property
    exact (eventually_ge_atTop N).mono fun i hi => packet_empty w i (hN i hi)
  · intro a b ha hb
    exact (ha.and hb).mono fun _ h => h.1.add h.2
  · intro c a ha
    exact ha.mono fun _ h => h.smul c

theorem EmptyAt.orthogonal {x : test} {i : ℕ} (hx : EmptyAt x i) :
    ⟪insertPair i x.val,x.val⟫_ℂ = 0 := odd_even hx.odd hx.even

theorem EmptyAt.distinct {x : test} {i : ℕ} (hx : EmptyAt x i) {j : ℕ} (hne : i ≠ j) :
    ⟪insertPair i x.val,insertPair j x.val⟫_ℂ = 0 := by
  apply odd_even hx.odd
  change reflectAt i (flipAt j x.val.val) = flipAt j x.val.val
  exact (site_commute Position₂.h hne _ _ x.val.val).trans (congrArg (flipAt j) hx.even)

theorem EmptyAt.amplitude {x : test} {i : ℕ} (hx : EmptyAt x i) (A : Prescription) :
    ⟪insertPair i x.val,A.evaluate x⟫_ℂ = (2 * (A.F i).pair) * ⟪x.val,x.val⟫_ℂ := by
  rw [hx.coefficient A (insertPair i x.val) hx.odd]
  exact congrArg (fun c => 2 * (A.F i).pair * c) ((flipAt i).inner_map_map x.val.val x.val.val)

theorem inserted_orthonormal (x : test) (hx : ‖x.val‖ = 1) (N : ℕ)
    (hN : ∀ i ≥ N, EmptyAt x i) :
    Orthonormal ℂ (fun j => insertPair (j+N) x.val) := by
  constructor
  · intro j
    exact ((flipAt (j+N)).norm_map x.val.val).trans hx
  · intro i j h
    exact (hN _ (Nat.le_add_left _ i)).distinct (by omega)

#print axioms odd_amplitude
#print axioms packet_empty
#print axioms empty_tail
#print axioms EmptyAt.orthogonal
#print axioms EmptyAt.distinct
#print axioms EmptyAt.amplitude
#print axioms inserted_orthonormal
end ADM.Gowdy.Operator
