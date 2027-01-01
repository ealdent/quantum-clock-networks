import SliceHorizonEcho

/-! # Closing both paths and restoring arbitrary field rays -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z ε e : ℝ}
abbrev Loop (w : Word) := Closed w .nil

variable {w v : Word} {m n : ℕ} {θ : ℝ}

theorem loop_area (hw : Loop w) (hn : w.length ≤ n) :
    16 * |w.area| ≤ (n:ℝ)^2 := by
  have h := hw.travel_bound
  simp only [Word.area,Word.travelA,Word.travelB,sub_zero,add_zero] at h
  have he := hw.left.total.trans (Nat.cast_le.mpr hn)
  have hp := add_nonneg w.travel.1 ((abs_nonneg _).trans w.travel.2.1)
  linarith only [h,pow_le_pow_left₀ hp he 2,sq_nonneg (w.travelA-w.travelB)]

theorem loop_bound (hw : Loop w) (hv : Loop v) (ha : w.length ≤ n) (hb : v.length ≤ n) :
    8 * |w.area-v.area| ≤ (n:ℝ)^2 := by
  linarith only [loop_area hw ha,loop_area hv hb,abs_sub w.area v.area]

theorem together (hw : Loop w) (hv : Loop v) : Closed w v :=
  ⟨hw.endA.trans hv.endA.symm,hw.endB.trans hv.endB.symm,hw.left,hv.left⟩

theorem loop_scalar (P : Pairing θ) (hw : Loop w) :
    w.play P = circle (w.area*θ) • (1:Op) := by
  rw [w.form,hw.endA,hw.endB,Word.x,Word.y,P.a0,P.b0,one_mul]

/-- Every outcome returns the original field ray if it has nonzero
    weight. The scalar is independent of the state. -/
theorem restore (P : Pairing θ) (hw : Loop w) (hv : Loop v) (a : ℝ) (b : Bool) :
    ∃ z : ℂ, ∀ x : Space, output P w v a b x = z • x := by
  refine ⟨((↑(1/2:ℝ)):ℂ) * (circle (w.area*θ)+bias b*(circle a*circle (v.area*θ))),?_⟩
  intro x
  rw [output,loop_scalar P hw,loop_scalar P hv,ContinuousLinearMap.smul_apply,← Complex.coe_smul (1/2:ℝ)]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,mul_smul,add_smul]

theorem echo_cost {r : ℝ} (hr : |r| ≤ 1) (m : ℕ) :
    Loop (echo m r) ∧ (echo m r).confined 1 ∧ (echo m r).length = 8*m+4 ∧
    (echo m r).area = 4*m*r := by
  obtain ⟨hx,hy,hl,ha,hb,hc⟩ := echo_path hr m
  exact ⟨⟨hx,hy,hb,trivial⟩,hc,hl,ha⟩
#print axioms loop_area
#print axioms loop_bound
#print axioms together
#print axioms loop_scalar
#print axioms restore
#print axioms echo_cost

end ADM.Slice.GraphFlux.ProperNormal.Horizon
