import TorusOrbitBoundChoice

/-! # An admissible moving test built from two possibly signed trials -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

variable {x y u₁ u₂ x' y' : ℝ}
open scoped ContDiff


theorem soft_bound (hd : 0 < δ) {A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |soft δ x y| ≤ max A B + δ := by
  obtain ⟨hl,hu⟩ := soft_window hd x y
  have he : min x y ≤ max A B :=
    (min_le_left _ _).trans ((le_abs_self _).trans (hx.trans (le_max_left _ _)))
  have hv : -(max A B) ≤ min x y :=
    le_min (abs_le.mp (hx.trans (le_max_left _ _))).1
      (abs_le.mp (hy.trans (le_max_right _ _))).1
  rw [abs_le]
  constructor <;> linarith

def Probe.smaller (hd : 0 < δ) {κ : Type} (P Q : Probe κ) : Probe κ where
  value z := soft δ (P.value z) (Q.value z)
  cap := max P.cap Q.cap + δ
  bounded z := soft_bound hd (P.bounded z) (Q.bounded z)
  measurable := (soft_smooth hd).continuous.measurable.comp
    (P.measurable.prodMk Q.measurable)

def Probe.blend (hd : 0 < δ) {κ : Type} (P Q V W : Probe κ) : Probe κ where
  value z := share δ (P.value z) (Q.value z) * V.value z +
    (1-share δ (P.value z) (Q.value z)) * W.value z
  cap := max V.cap W.cap
  bounded z := by
    refine (share_error hd _ _ ((V.bounded z).trans (le_max_left _ W.cap))
      ((W.bounded z).trans (le_max_right V.cap _))).trans_eq ?_
    ring
  measurable := by
    have h : Measurable (fun z => share δ (P.value z) (Q.value z)) :=
      (share_cont hd).measurable.comp (P.measurable.prodMk Q.measurable)
    exact (h.mul V.measurable).add ((measurable_const.sub h).mul W.measurable)

def Trial.smaller (hd : 0 < δ) (P Q : Trial T R) : Trial T R where
  val t := (P.val t).smaller hd (Q.val t)
  rate t := (P.val t).blend hd (Q.val t) (P.rate t) (Q.rate t)
  cap := max P.cap Q.cap + δ
  size t z := soft_bound hd (P.size t z) (Q.size t z)
  cost :=
    let k := max P.cost Q.cost
    let m := (soft_jet hd (max P.cap Q.cap)).choose
    m*k+m*k*k
  jet t ht := by
    have he (z : Mode R → ℂ) :
        ((P.val t).value z,(Q.val t).value z) ∈
          Metric.closedBall (0 : ℝ × ℝ) (max P.cap Q.cap) := by
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le_max (P.size t z) (Q.size t z)
    exact (soft_jet hd (max P.cap Q.cap)).choose_spec.chain
      ((P.jet t ht).pair (Q.jet t ht)) he
  slo t ht := by
    obtain ⟨L,hL⟩ := P.slo t ht
    obtain ⟨M,hM⟩ := Q.slo t ht
    refine ⟨L+M,?_⟩
    filter_upwards [hL,hM] with l hl hm z
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (soft_lip hd _ _ _ _) (abs_nonneg _)).trans ?_
    rw [mul_add,← abs_mul,← abs_mul]
    exact add_le_add (hl z) (hm z)
  derivative t ht z := soft_deriv hd (P.derivative _ ht z) (Q.derivative _ ht z)

#print axioms Trial.smaller
end ADM.Quantum.Osgood
