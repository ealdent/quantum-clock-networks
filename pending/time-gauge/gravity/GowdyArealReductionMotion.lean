import GowdyArealReductionExact

/-! # Actual developments and changes of scale satisfy the variational hypotheses -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

namespace Path
variable {z : Path} {a ε : ℝ}

open scoped ENat
open Cauchy
variable {l t : ℝ → ℝ} {φ γ : Field} {d : Data} {s c L : ℝ}

/-- No restriction that the scale remains constant along this path. -/
def moving (l t : ℝ → ℝ) (φ γ : Field) : Path := ⟨l,t,fun _ => φ,fun _ => γ⟩

theorem moving_valid (h : Development d s c φ γ)
    (hL : 0 < l a) (ht : 0 < t a)
    (hl : DifferentiableAt ℝ l a) (hT : DifferentiableAt ℝ t a) :
    (moving l t φ γ).Valid a := by
  have aux {v : Field} (hv : Regular v) (x : ℝ) :
      HasDerivAt (fun b => v (t b,x)) (dt v (t a,x) * deriv t a) a :=
    (hv.t (t a,x) ht).comp a hT.hasDerivAt
  have hcont {v : Field} (hv : Regular v) :
      Continuous (fun x => deriv (fun b => v (t b,x)) a) := by
    simp_rw [fun x => (aux hv x).deriv]
    exact (continuous_iff_continuousAt.mpr
      (fun x => (hv.xt (t a,x) ht).continuousAt)).mul continuous_const
  exact ⟨hL,ht,h.field.regular,h.potential.regular,h.reduced.potential h.potential.regular,
    hl,hT,fun x => (aux h.field.regular x).differentiableAt,
    fun x => (aux h.potential.regular x).differentiableAt,
    hcont h.field.regular,hcont h.potential.regular⟩

theorem moving_smooth (h : Development d s c φ γ)
    (hl : ∀ a, 0 < a → ContDiffAt ℝ 1 l a) (hT : ∀ a, 0 < a → ContDiffAt ℝ 1 t a)
    (ht : ∀ a, 0 < a → 0 < t a) :
    Smooth1 (Function.uncurry (moving l t φ γ).density) := by
  intro p hp
  have c₁ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => l y.1) p :=
    (hl p.1 hp).comp p contDiffAt_fst
  have c₂ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => (t y.1,y.2)) p :=
    ((hT p.1 hp).comp p contDiffAt_fst).prodMk contDiffAt_snd
  have aux {v : Field} (hv : Smooth2 v) :
      ContDiffAt ℝ 1 (fun y : ℝ × ℝ => v (t y.1,y.2)) p :=
    ((hv.at_point _ (ht p.1 hp)).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp p c₂
  exact (c₁.mul (aux h.potential)).add
    ((c₁.mul ((aux h.field).pow 2)).div_const (4:ℝ))

def physical (L : ℝ) (φ γ : Field) := moving (fun _ => L) (fun b => b/L) φ γ

theorem physical_action (h : Development d s c φ γ) (hε : ε^2 = 1)
    (hL : 0 < L) (ha : 0 < a) :
    let z := physical L φ γ
    z.admForm ε a + ε * deriv z.counter a =
      z.waveForm ε a - ε * z.hamiltonian ε a := by
  intro z
  have h₁ : z.Valid a := moving_valid h hL (div_pos ha hL)
    (differentiableAt_const _) (differentiableAt_id.div_const _)
  have h₂ : Smooth1 (Function.uncurry z.density) := moving_smooth h
    (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_id.div_const _)
    (fun _ h' => div_pos h' hL)
  have h₃ : z.R = id := by
    funext b
    exact mul_div_cancel₀ b hL.ne'
  have h₄ : deriv z.L a = 0 := deriv_const a L
  rw [exact_form h₁ hε h₂ ha,h₃,deriv_id,h₄,mul_zero,add_zero,mul_one]

end Path

#print axioms Path.moving_valid
#print axioms Path.moving_smooth
#print axioms Path.physical_action

end ADM.Gowdy.ArealReduction
