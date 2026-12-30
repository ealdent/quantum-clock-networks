import TorusOrbitEnergyUniform

/-! # Interpolation of the free inputs from their physical comoving size -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


open LatticeGauge (square)

theorem field_mass (A : Tensor R) (i j : I) :
    avg (A i j * A i j) ≤ avg (pair A A) := by
  simp only [pair,map_sum,← sq]
  exact (Finset.single_le_sum (f := fun k => avg ((A i k)^2))
    (fun _ _ => square _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, avg ((A l k)^2))
      (fun _ _ => Finset.sum_nonneg fun _ _ => square _) (Finset.mem_univ i))

theorem field_interpolate {A : ChartState → Tensor R} {i j : I}
    (hf : JetBound s a 0 (fun d => A d i j))
    (hl : ∀ d ∈ domain s a, avg (pair (A d) (A d)) ≤ comovingSq d) :
    JetBound s a 7 (fun d => A d i j) := by
  apply hf.interpolate (n:=8) _ (by decide) (by decide)
  refine ⟨1,zero_le_one,fun d hd => ?_⟩
  rw [pow_add,radiusTT_pow,one_mul,← sq,sizeTT_sq]
  exact (field_mass _ _ _).trans (hl d hd)

theorem X_small (w : Window u a) (i j : I) :
    JetBound s a 7 (fun d => u.X d i j) := by
  refine field_interpolate (A:=u.X) (X_uniform w i j) fun d hd => ?_
  rw [u.X_eq (w.inside _ hd),← mass_frame]
  exact le_add_of_nonneg_right (physicalMass_pos _)

theorem K_small (w : Window u a) (i j : I) :
    JetBound s a 7 (fun d => u.K d i j) := by
  refine field_interpolate (A:=u.K) (K_uniform w i j) fun d hd => ?_
  rw [u.K_eq (w.inside _ hd),← mass_frame]
  exact le_add_of_nonneg_left (physicalMass_pos _)

theorem pair_jets {A B : ChartState → Tensor R}
    (hA : ∀ i j, JetBound s a m (fun d => A d i j))
    (hB : ∀ i j, JetBound s a n (fun d => B d i j)) :
    JetBound s a (m+n) (fun d => pair (A d) (B d)) := by
  unfold pair
  refine JetBound.sum _ fun i _ => JetBound.sum _ fun j _ => ?_
  exact (hA i j).mul (hB i j)

theorem dot_jets {A B : ChartState → Vec R}
    (hA : ∀ i, JetBound s a m (fun d => A d i))
    (hB : ∀ i, JetBound s a n (fun d => B d i)) :
    JetBound s a (m+n) (fun d => dot (A d) (B d)) := by
  unfold dot
  refine JetBound.sum _ fun i _ => ?_
  exact (hA i).mul (hB i)

theorem both_jets {A B : ChartState → Tensor R}
    (hA : ∀ i j, JetBound s a m (fun d => A d i j))
    (hB : ∀ i j, JetBound s a n (fun d => B d i j)) (i j : I) :
    JetBound s a (m+m+n) (fun d => both (A d) (B d) i j) := by
  unfold both
  rw [Nat.add_assoc]
  refine JetBound.sum _ fun k _ => (hA i k).mul (JetBound.sum _ fun l _ => ?_)
  exact (hA j l).mul (hB k l)

#print axioms X_small
#print axioms K_small
#print axioms pair_jets
#print axioms both_jets
end ADM.Quantum.Osgood
