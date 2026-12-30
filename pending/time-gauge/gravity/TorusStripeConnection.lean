import TorusStripeWeyl

/-! # At a crest the spatial connection is stationary to first order -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}

open EinsteinKinetic (MatJet scaled_connection)

theorem speed_crest (p : ℝ) (k i j : I) :
    eval 0 (chart.d k (frame (rate p) i j)) = 0 := by
  simp only [rate,map_add,map_smul,frame_mode,frame_axis,Pi.add_apply,Pi.smul_apply,
    Derivation.map_smul]
  have e₂ : chart.d k 2 = 0 := by rw [show (2:R) = 1+1 by ring,map_add]; simp
  fin_cases i <;> fin_cases j <;> simp [block,d_cs,apply_ite,e₂]

theorem first_crest {P : ℝ → Q} (h : P 0 = flat 0)
    (hq : MatJet (fun t => (g (P t)).q) (frame (rate p))) (l i j : I) :
    HasDerivAt (fun t => eval 0 (firstKind chart (g (P t)).q l i j)) 0 0 ∧
    eval 0 (firstKind chart (g (P 0)).q l i j) = 0 := by
  have e (a b k : I) :
      HasDerivAt (fun t => eval 0 (chart.d k ((g (P t)).q a b))) 0 0 := by
    have he := ((hq a b).d k).base.pointwise 0
    rwa [speed_crest] at he
  constructor
  · have he := (((e l j i).add (e l i j)).sub (e i j l)).const_mul (eval 0 (half R))
    simpa only [firstKind,map_mul,map_add,map_sub,zero_add,sub_zero,mul_zero] using he
  · simp [h,flat_q,firstKind,delta,apply_ite]

theorem connection_crest {P : ℝ → Q} (h : P 0 = flat 0)
    (hq : MatJet (fun t => (g (P t)).q) (frame (rate p))) (a i j : I) :
    HasDerivAt (fun t => eval 0 ((g (P t)).G a i j)) 0 0 := by
  obtain ⟨B,hB⟩ := inverse_exists hq
  have e (l : I) : HasDerivAt
      (fun t => eval 0 ((g (P t)).b a l * firstKind chart (g (P t)).q l i j)) 0 0 := by
    obtain ⟨he,hz⟩ := first_crest h hq l i j
    have he' := ((hB a l).base.pointwise 0).mul he
    simpa only [map_mul,hz,mul_zero,zero_add] using he'
  change HasDerivAt (fun t => eval 0 (levi chart (g (P t)).q (g (P t)).b a i j)) 0 0
  simpa only [levi,Fin.sum_univ_three,map_add,zero_add] using ((e 0).add (e 1)).add (e 2)

theorem normal_connection (h : ADMAt b γ 0) (hi : γ 0 = data s H p)
    (hp : SmallWave p) (a i j : I) :
    let F := path b γ 0
    eval 0 (Spacetime.nD (F 0) (fun t => (F t).m.G a i j)) = 0 := by
  have hd := h.inside
  rw [hi] at hd
  have hr : Spacetime.Regular (path b γ 0 0)
      (fun t => (path b γ 0 t).m.G a i j) :=
    Spacetime.gamma_regular h (some a) (some i) (some j)
  have he := connection_crest (normalized_zero hd hi) (normalized_jet h hi hp) a i j
  simp only [normalized,scaled_connection] at he
  have he₀ : (path b γ 0 0).m.G = 0 := by
    rw [start,hi]
    change (g (u.z (data s H p))).G = _
    rw [Atlas.z,scaled_connection,core hd,HJ.origin_connection]
  dsimp only
  rw [hr.eval_nD 0,he₀]
  simp only [path,zero_add,leaf,he.deriv]
  simp [Electric.Chart.dir]

#print axioms normal_connection

end ADM.Quantum.TorusAtlas.Stripe
