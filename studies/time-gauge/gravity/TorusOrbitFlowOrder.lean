import TorusOrbitFlowChart

/-! # Ordered Heisenberg products with independently chosen times -/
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

open AntiWick.Infinite

/-- The parameter can be the full vector of measurement times. -/
structure Query (T : ℝ) (ι : Type) where
  test : Detector
  cont : Continuous test.value
  time : ι → ℝ
  bound : ∀ j, |time j| ≤ T

variable {ι : Type}

def Query.op (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) (j : ι) (e : Query T ι) : End :=
  pull (atPlanck β h) ρ w (e.time j) e.test

def Query.value (α : ℝ → Labels) (j : ι) (e : Query T ι) : ℂ :=
  e.test.value (α (e.time j))

theorem Query.acts (e : Query T ι) (h : ℝ) (j : ι) (v : ↥neutral) :
    ‖e.op β ρ w h j v‖ ≤ e.test.cap * ‖v‖ := by
  let A := clockU (atPlanck β h) ρ w (e.time j)
  let B := e.test.dilate (atPlanck β h).unit
  change ‖A.symm (B.act (A v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (B.toProbe.op.le_of_opNorm_le B.toProbe.norm_le (A v).val).trans_eq
    (congrArg (e.test.cap * ·) (A.norm_map v))

theorem value_bound (l : List (Query T ι)) (j : ι) :
    ‖(l.map (Query.value α j)).prod‖ ≤ (l.map (fun e => e.test.cap)).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul]
    have hb : ‖e.value α j‖ ≤ e.test.cap := by
      rw [Query.value,Complex.norm_real,Real.norm_eq_abs]
      exact e.test.bounded _
    exact mul_le_mul hb ih (norm_nonneg _) ((norm_nonneg _).trans hb)

theorem op_product_error (A B : End) (d e : ℂ) (v : ↥neutral) :
    (A*B) v - (d*e) • v = A (B v - e • v) + e • (A v - d • v) := by
  rw [ContinuousLinearMap.mul_apply,map_sub,map_smul,smul_sub,smul_smul,mul_comm e]
  abel

def Reads (T : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (α : ℝ → Labels) (x : ℝ → ι → ↥neutral) : Prop :=
  ∀ B : Detector, Continuous B.value → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (j : ι) (t : ℝ), |t| ≤ T →
      ‖pull (atPlanck β h) ρ w t B (x h j) - (B.value (α t):ℂ) • x h j‖ < ε

theorem Reads.products {x : ℝ → ι → ↥neutral} (p : Reads T β ρ w α x)
    (l : List (Query T ι)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j,
      ‖(l.map (Query.op β ρ w h j)).prod (x h j) -
        (l.map (Query.value α j)).prod • x h j‖ < ε := by
  induction l with
  | nil =>
    intro ε hε
    exact Eventually.of_forall (by intro j k; simpa using hε)
  | cons e l ih =>
    intro ε hε
    let M := (l.map (fun g => g.test.cap)).prod
    let L := |e.test.cap| + |M| + 1
    have hL : 0 < L := by unfold L; positivity
    let δ := ε/L
    have hd : 0 < δ := div_pos hε hL
    filter_upwards [ih δ hd,p e.test e.cont δ hd] with h ht he j
    simp only [List.map_cons,List.prod_cons]
    rw [op_product_error]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]
    have hv : ‖(l.map (Query.value α j)).prod‖ ≤ |M| :=
      (value_bound l j).trans (le_abs_self _)
    have hi := (e.acts (β:=β) (ρ:=ρ) (w:=w) h j _).trans
      (mul_le_mul (le_abs_self _) (ht j).le (norm_nonneg _) (abs_nonneg _))
    have hb := mul_le_mul hv (he j (e.time j) (e.bound j)).le (norm_nonneg _) (abs_nonneg _)
    refine (add_le_add hi hb).trans_lt ?_
    have hk : L * δ = ε := mul_div_cancel₀ ε hL.ne'
    unfold L at hk
    linarith only [hd,hk]

#print axioms Reads.products
end ADM.Quantum.Osgood
