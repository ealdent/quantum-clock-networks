import MomentGraphProduct

/-! # ADM values and the excited insertion at finite polynomial cutoffs -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130
open Order Order.Family


variable (c a m : ℝ) (α : ℂ) {p : ℕ → Wave} {z : Q}

theorem product_value (hp : p ∈ tower invariantRatio) (hz : ShapeTime.Regular z) :
    Tendsto (fun i : ℕ × ℕ => (polynomialWave c a m α p i.1 i.2).val z) jointFilter
      (𝓝 (Complex.exp ((Taylor.phase c a m).value z) * readPower α z p)) :=
  by
    have h := product_ADM c a m α (xs := []) (by simp [ADMword]) hp hz
    have e : Family.act 1 p = p := rfl
    simpa only [Taylor.run,List.foldl_nil,Module.End.one_apply,wordValue,e] using h

theorem product_H (B : Theory) (N : R)
    (hp : p ∈ tower invariantRatio) (hz : ShapeTime.Regular z) :
    Tendsto (fun i : ℕ × ℕ => (H B.u B.Λ N
        (polynomialWave B.c B.a B.m α p i.1 i.2)).val z) jointFilter
      (𝓝 (Complex.exp ((Taylor.phase B.c B.a B.m).value z) *
         readPower α z (Family.act (B.op N) p))) := by
  have h : ADMword [H B.u B.Λ N] := by
    intro A hA
    obtain rfl := List.mem_singleton.mp hA
    exact Or.inl ⟨_,_,_,rfl⟩
  simpa only [Taylor.run,List.foldl_cons,List.foldl_nil,id_eq,one_mul,wordValue,Theory.op]
    using product_ADM B.c B.a B.m α h hp hz

theorem product_D (X : Vec R) (hp : p ∈ tower invariantRatio) (hz : ShapeTime.Regular z) :
    Tendsto (fun i : ℕ × ℕ => (D X (polynomialWave c a m α p i.1 i.2)).val z) jointFilter
      (𝓝 (Complex.exp ((Taylor.phase c a m).value z) * readPower α z (Family.act (D X) p))) := by
  have h : ADMword [D X] := by
    intro A hA
    obtain rfl := List.mem_singleton.mp hA
    exact Or.inr ⟨_,rfl⟩
  simpa only [Taylor.run,List.foldl_cons,List.foldl_nil,id_eq,one_mul,wordValue,frame_D]
    using product_ADM c a m α h hp hz

theorem spatial_cutoff (X : Vec R) (w : Wave) (hw : D X w = 0) (k : ℕ) :
    D X (Taylor.cutoff (Taylor.phase c a m) w k) = 0 := by
  have h : Commute (D X) (Taylor.phase c a m).op := by
    apply sub_eq_zero.mp
    change br (D X) (Taylor.phase c a m).op = 0
    simp only [Taylor.phase,right_add,right_smul,D_volume_mult,static_curvature X,
      static_square X,smul_zero,add_zero]
  have e (j : ℕ) : D X (((Taylor.phase c a m).op ^ j) w) = 0 := by
    rw [← Module.End.mul_apply,(h.pow_right j).eq,Module.End.mul_apply,hw,map_zero]
  simp only [Taylor.cutoff,Taylor.term,map_sum,map_smul,e,smul_zero,Finset.sum_const_zero]

/-- Spatial invariance holds as a wave identity at each finite pair of
cutoffs, including configurations outside the regular chart. -/
theorem insertion_spatial_exact (X : Vec R) (n k : ℕ) :
    D X (polynomialWave c a m α (insertion 1) n k) = 0 := by
  apply spatial_cutoff
  rw [sumWave_act,excited_spatial]
  simp only [sumWave,Pi.zero_apply,smul_zero,Finsupp.sum,Finset.sum_const_zero]

theorem insertion_limit (r : ℝ) (hz : ShapeTime.Regular z) :
    Tendsto (fun n => (polynomialWave c a m (alpha m r) (insertion 1) n n).val z) atTop
      (𝓝 (Complex.exp ((Taylor.phase c a m).value z) * value m r z)) := by
  have h := product_value c a m (alpha m r) (tower_insertions 1) hz
  rw [readPower_insertion] at h
  exact along_diagonal h


/-- Every null representative goes to zero after every fixed finite
constraint word. This addresses the graph of the specialized sector,
including the termwise leading cancellation at all prescribed lapses. -/
theorem product_null (B : Theory) {xs : List Op} (h : ADMword xs)
    (hp : p ∈ (excited B).null) (hz : ShapeTime.Regular z) :
    Tendsto (fun i : ℕ × ℕ => (Taylor.run id xs
      (polynomialWave B.c B.a B.m (excited B).α p i.1 i.2)).val z) jointFilter (𝓝 0) := by
  have e := product_ADM B.c B.a B.m (excited B).α h ((excited B).null_le hp) hz
  have u : Preserves (excited B).space (Taylor.run (frame B.c B.a B.m) xs) :=
    preserves_run (h.preserves B.c B.a B.m invariantRatio)
  obtain ⟨q,hq,he⟩ := (excited B).preserves_null u hp
  rw [wordValue,←he,readPower_shift _ hz hq,mul_zero] at e
  exact e

/-- The leading normal defect belongs to the graph kernel. The full
normal remainder need not vanish at this finite configuration. -/
theorem product_leading (B : Theory) (N : R) {xs : List Op} (h : ADMword xs)
    (hz : ShapeTime.Regular z) :
    Tendsto (fun i : ℕ × ℕ => (Taylor.run id xs
      (polynomialWave B.c B.a B.m (excited B).α (excitedTerm B N) i.1 i.2)).val z)
      jointFilter (𝓝 0) :=
  product_null B h (excited_null B N) hz

#print axioms product_null
#print axioms product_leading

#print axioms product_value
#print axioms product_H
#print axioms product_D
#print axioms insertion_spatial_exact
#print axioms insertion_limit
end ADM.Quantum.Response.Mellin
