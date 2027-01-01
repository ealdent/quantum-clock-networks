import TorusOrbitEnergyDensity

/-! # Inverse metric and the first derivative of the physical metric -/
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


theorem cof_jets {A : ChartState → Tensor R}
    (hA : ∀ i j, JetBound s a 0 (fun d => A d i j)) (i j : I) :
    JetBound s a 0 (fun d => cof (A d) i j) := by
  fin_cases i <;> fin_cases j <;> simp [cof] <;>
    exact ((hA _ _).mul (hA _ _)).sub ((hA _ _).mul (hA _ _))

theorem core_b_uniform (w : Window u a) (i j : I) :
    JetBound s a 0 (fun d => (Quantum.g (u.core d)).b i j) :=
  ((core_w_uniform w).mul (core_w_uniform w)).mul
    (cof_jets (A:=fun d => (Quantum.g (u.core d)).q) (core_q_uniform w) i j)

theorem act_jets {A B : ChartState → Tensor R}
    (hA : ∀ i j, JetBound s a m (fun d => A d i j))
    (hB : ∀ i j, JetBound s a n (fun d => B d i j)) (i j : I) :
    JetBound s a (m+n) (fun d => act (A d) (B d) i j) := by
  unfold act
  exact JetBound.sum _ fun k _ => (hA i k).mul (hB k j)

theorem core_b_small (w : Window u a) (i j : I) :
    JetBound s a 7 (fun d => ((Quantum.g (u.core d)).b - (delta : Tensor R)) i j) := by
  have h := act_jets (A:=fun d => (Quantum.g (u.core d)).b) (B:=u.X)
    (core_b_uniform w) (X_small w) i j
  apply h.neg.congr
  intro d _
  have hi := (Quantum.g (u.core d)).inverse
  rw [u.metric,act_add,act_delta] at hi
  have hh := congrFun (congrFun hi i) j
  simp only [Pi.add_apply] at hh
  simp only [Pi.sub_apply,← hh,sub_add_cancel_left]

theorem kind_flat (A : Tensor R) (k i j : I) :
    firstKind chart (delta+A) k i j = firstKind chart A k i j := by
  have hd (k i j : I) : chart.d k ((delta : Tensor R) i j) = 0 := by
    by_cases h : i=j <;> simp [delta,h]
  simp only [firstKind,Pi.add_apply,map_add,hd,zero_add]

theorem core_kind (w : Window u a) (k i j : I) :
    JetBound s a 7 (fun d => firstKind chart (Quantum.g (u.core d)).q k i j) := by
  simp only [u.metric,kind_flat]
  unfold firstKind
  exact (JetBound.const (half R)).mul
    ((((X_small w k j).d i).add ((X_small w k i).d j)).sub ((X_small w i j).d k))

theorem core_G (w : Window u a) (k i j : I) :
    JetBound s a 7 (fun d => (Quantum.g (u.core d)).G k i j) := by
  change JetBound _ _ _ (fun d => ∑ l, (Quantum.g (u.core d)).b k l *
    firstKind chart (Quantum.g (u.core d)).q l i j)
  exact JetBound.sum _ fun l _ => (core_b_uniform w k l).mul (core_kind w l i j)

theorem core_G_error (w : Window u a) (k i j : I) :
    JetBound s a 14 (fun d => (Quantum.g (u.core d)).G k i j -
      firstKind chart (u.X d) k i j) := by
  have h := JetBound.sum (A:=fun d l => ((Quantum.g (u.core d)).b - (delta : Tensor R)) k l *
      firstKind chart (Quantum.g (u.core d)).q l i j) Finset.univ
      fun l _ => (core_b_small w k l).mul (core_kind w l i j)
  apply h.congr
  intro d _
  change _ = levi chart (Quantum.g (u.core d)).q (Quantum.g (u.core d)).b k i j - _
  simp only [levi,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,u.metric,kind_flat]
  simp [delta]

#print axioms core_b_small
#print axioms core_G
#print axioms core_G_error
end ADM.Quantum.Osgood
