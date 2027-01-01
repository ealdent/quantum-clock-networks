import ScaleTTBase

/-! # Circular metric directions and the parity of the chart cubic -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace
open LatticeCharge (Site)
open LatticeChart Bargmann LatticeReduced
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S : Finset Site} (b : Frame)

/-- The two circular components of a displacement with metric x and zero momentum. -/
def Frame.metricDirection (x : Coord S) (i : Mode S) : ℂ :=
  ⟨b.width i.1.val / (2*b.unit) * x i.1 0,
   b.width i.1.val / (2*b.unit) * (if i.2 then x i.1 1 else -x i.1 1)⟩

theorem Frame.decode_metricDirection (x : Coord S) :
    b.decode S (0,b.metricDirection x) = (0,x,0) := by
  change (0,b.q (b.metricDirection x),b.p (b.metricDirection x)) = _
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i j
  · have hw := (b.pos i.val).ne'
    have hu := b.positive.ne'
    fin_cases j <;> simp [q,metricDirection] <;> field_simp <;> ring
  · fin_cases j <;> simp [p,metricDirection]

theorem Frame.decode_I_metricDirection (x p : Coord S)
    (hp : ∀ i j, p i j = b.width i.val ^ 2 * x i j) :
    b.decode S (0,Complex.I • b.metricDirection x) = (0,0,p) := by
  change (0,b.q (Complex.I • b.metricDirection x),b.p (Complex.I • b.metricDirection x)) = _
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i j
  · fin_cases j <;> simp [q,metricDirection]
  · have hu := b.positive.ne'
    fin_cases j <;> simp [Frame.p,metricDirection,hp] <;> field_simp <;> ring

theorem Triple.kinetic_neg (A B : Tensor R) :
    kineticCubic A (-B) = kineticCubic A B := by
  rw [kineticCubic,kineticCubic,act_neg,neg_act,
    show -act A B + -act B A = -(act A B + act B A) by abel]
  have hn (C D : Tensor R) : pair (-C) (-D) = pair C D := by
    rw [← zero_sub C,← zero_sub D,sub_pair,zero_pair,pair_sub,pair_zero,zero_sub,zero_sub,neg_neg]
  rw [hn]

theorem Triple.cubic_neg (r : ℝ) (x p : Coord S) :
    cubic r (field x) (field (-p)) = cubic r (field x) (field p) := by
  have he : field (-p) = -field p := by
    apply eq_neg_of_add_eq_zero_left
    rw [← field_add,neg_add_cancel,field_zero]
  rw [he,cubic,cubic,dual,smul_neg,Triple.kinetic_neg]
  rfl

theorem Triple.cubic_metric (r : ℝ) (A : Tensor R) :
    cubic r A 0 = Real.exp r * (-curvatureCubic A) := by
  simp [cubic,dual,kineticCubic,zero_pair]

theorem Triple.cubic_momentum (r : ℝ) (B : Tensor R) :
    cubic r 0 B = 0 := by
  have he : curvatureCubic 0 = 0 := by
    simp [curvatureCubic,EinsteinVertex.contract_eq,EinsteinVertex.raised]
  simp [cubic,he,kineticCubic,zero_act,act_zero,pair_zero]

#print axioms Frame.decode_metricDirection
#print axioms Frame.decode_I_metricDirection
#print axioms Triple.kinetic_neg
#print axioms Triple.cubic_neg
#print axioms Triple.cubic_metric
#print axioms Triple.cubic_momentum
end ADM.Quantum.ScaleTT
