import HalfVariancePolynomial

/-! # Spatial invariance forces many variations to vanish
For a polynomial fixed by every shift, its null directions are stable
under the half-density Lie derivative. Two additional test multipliers
then give every multiple of a finite-codimension family of directions.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open TorusSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 230000

theorem finite_labels (p : P) : ∃ s : Finset R, ∀ k, (∀ f ∈ s, B f k = 0) → d k p = 0 := by
  classical
  induction p using polys_induction with
  | constant z => exact ⟨∅,fun k _ => d_lit k z⟩
  | add p q ih ik =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := ik
    refine ⟨s ∪ t,fun k hk => ?_⟩
    rw [map_add,hs k (fun f hf => hk f (Finset.mem_union_left _ hf)),
      ht k (fun f hf => hk f (Finset.mem_union_right _ hf)),zero_add]
  | step g p ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨insert g s,fun k hk => ?_⟩
    rw [d_step,hk g (Finset.mem_insert_self _ _),hs k
      (fun f hf => hk f (Finset.mem_insert_of_mem hf)),zero_smul,mul_zero,zero_add]

variable {p : P}

theorem killed_transport (hp : ∀ X, D X p = 0) {k : R} (hk : d k p = 0)
    (X : Vec R) : d (transport X k) p = 0 := by
  have h := d_D X k p
  rw [hp X,map_zero,hk,map_zero,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at h
  exact (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero

theorem transport_difference (X : Vec R) (r k : R) :
    k * chart.dir X r = (2:ℝ) • (transport X (r*k) + (-1:ℝ) • transport (r • X) k) := by
  have he : chart.dir (r • X) k = r * chart.dir X k := by
    simp only [Electric.Chart.dir,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [transport,transport,he,Electric.Chart.div_mul,Electric.Chart.dir_mul]
  apply eval_ext
  intro x
  simp only [map_mul,map_smul,map_add,smul_eq_mul]
  ring

theorem killed_dir (hp : ∀ X, D X p = 0) {k r : R} (hk : d k p = 0)
    (hr : d (r*k) p = 0) (X : Vec R) : d (k * chart.dir X r) p = 0 := by
  rw [transport_difference,d_smul,d_add,d_smul,killed_transport hp hr,
    killed_transport hp hk,smul_zero,zero_add,smul_zero]

private theorem circle_dir (g : R) :
    chart.dir (fun _ => g*cs 0) (sn 0) + chart.dir (fun _ => -g*sn 0) (cs 0) = g := by
  simp only [Electric.Chart.dir,d_sn,d_cs,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  calc
    _ = g*(sn 0 ^ 2 + cs 0 ^ 2) := by ring
    _ = g := by rw [circle,mul_one]

theorem killed_ideal (hp : ∀ X, D X p = 0) {k : R} (hk : d k p = 0)
    (hs : d (sn 0*k) p = 0) (hc : d (cs 0*k) p = 0) (g : R) : d (k*g) p = 0 := by
  rw [← circle_dir g,mul_add,d_add,killed_dir hp hk hs,killed_dir hp hk hc,zero_add]

theorem finite_annihilator (hp : ∀ X, D X p = 0) :
    ∃ s : Finset R, ∀ k, (∀ f ∈ s, B f k = 0) → ∀ g, d (k*g) p = 0 := by
  classical
  obtain ⟨s,hs⟩ := finite_labels p
  refine ⟨s ∪ (s.image (fun f => f*sn 0) ∪ s.image (fun f => f*cs 0)),fun k hk => ?_⟩
  refine killed_ideal hp (hs k (fun f hf => hk f (Finset.mem_union_left _ hf))) ?_ ?_
  · apply hs
    intro f hf
    rw [B,← mul_assoc]
    exact hk _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hf)))
  · apply hs
    intro f hf
    rw [B,← mul_assoc]
    exact hk _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hf)))

#print axioms finite_labels
#print axioms transport_difference
#print axioms finite_annihilator
end ADM.Quantum.HalfFock.Variance
