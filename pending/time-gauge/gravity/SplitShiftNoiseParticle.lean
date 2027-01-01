import SplitNodalWickBase
import SplitFlatResponse
import SplitThreeTrans

/-! # One-particle coefficients of a displaced Wick block in all raw slots -/
noncomputable section
namespace ADM.Split.ShiftNoise
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Semi (displaced)
variable {n : ℕ}

/-- A single coordinate field applied to the Fourier vacuum. -/
def particle (w : Cell n × Slot) : Repeat.State := (Fock n).φ (w.1,w.2,false) 1

private theorem symmetric (a : Addr n Slot) (v w : Repeat.State) :
    Grid.gram ((Fock n).φ a v) w = Grid.gram v ((Fock n).φ a w) := by
  rw [← Family.W_one]
  exact Wave.Frame.wick_symmetric _ _ _ _

theorem particle_zero (w : Cell n × Slot) : Grid.gram (particle w) 1 = 0 := by
  rw [particle, symmetric, ← Family.W_one, Fock, W.system, Wave.Frame.vacuum]

theorem particle_gram (w v : Cell n × Slot) :
    Grid.gram (particle w) (particle v) =
      if w = v then ((count n / 2 : ℝ) : ℂ) else 0 := by
  have hr : ((Wave.Cube.frame (n+1)).t : ℂ)^2 = ((count n / 2 : ℝ) : ℂ) := by
    change (Wave.Cube.siteScale (n+1) : ℂ)^2 = _
    rw [← Complex.ofReal_pow, Wave.Cube.siteScale_sq, count]
  rw [particle, particle, symmetric, Fock, W.system, Wave.Frame.two_point]
  rcases w with ⟨x, a⟩
  rcases v with ⟨y, b⟩
  simp only [Grid.C, Prod.mk.injEq, hr]

/-- The two vacuum commutators recover the complex coefficient without
assuming that the inserted operator is symmetric. -/
theorem particle_commutator (w : Cell n × Slot) (X : Repeat.End) :
    2 * Grid.gram (particle w) (X 1) =
      Complex.I * vacuum (Repeat.act ((Fock n).φ (w.1,w.2,false)) X) -
        vacuum (Repeat.act ((Fock n).φ (w.1,w.2,true)) X) := by
  simp only [act_def, map_smul, map_sub, smul_eq_mul, particle, vact, Module.End.mul_apply,
    ← symmetric, FlatPair.P_on_vac, Grid.gram_smul_left, Grid.gram_smul_right, Complex.conj_I]
  linear_combination 2 * Grid.gram ((Fock n).φ (w.1,w.2,false) 1) (X 1) * Complex.I_sq

private theorem translation (z : Raw n) (d : ℝ) (w : Cell n × Slot) (b : Bool) :
    Varies (displaced (Fock n) z d) ((Fock n).φ (w.1,w.2,b))
      (fun a => ((if b then -d else d) * count n) * hit (w.1,w.2,!b) a) := by
  intro a
  rw [Semi.displaced_φ, map_add, map_smul, act_right, smul_zero, zero_add,
    map_smul, Three.varies_raw, smul_smul, ← Complex.ofReal_mul]
  rcases a with ⟨x, j, p⟩
  by_cases hx : x = w.1
  · subst x
    by_cases hj : j = w.2
    · subst j
      cases b <;> cases p <;> simp [hit, symp]
    simp [hit, symp, hj, Ne.symm hj]
  simp [hit, symp, hx, Ne.symm hx]

theorem vacuum_derivative (z : Raw n) (d : ℝ) (w : Cell n × Slot) (b : Bool)
    (P : Chart n Slot) :
    vacuum (Repeat.act ((Fock n).φ (w.1,w.2,b)) (P.wick (displaced (Fock n) z d))) =
      (((if b then -d else d) * (count n * coord P.eval (w.1,w.2,!b) z) : ℝ) : ℂ) := by
  have hd (a : Addr n Slot) : (traced (hit a) P).eval z = coord P.eval a z := by
    have h := at_line z (hit a) P 0
    rw [show line z (hit a) 0 = z by funext i; simp [line]] at h
    exact h.deriv.symm
  rw [(translation z d w b).wick, FlatPair.wick_linear, map_smul, smul_eq_mul,
    FlatPair.vac_displaced, hd, ← Complex.ofReal_mul, mul_assoc]

theorem particle_response (z : Raw n) (d : ℝ) (P : Chart n Slot) (w : Cell n × Slot) :
    Grid.gram (particle w) (P.wick (displaced (Fock n) z d) 1) =
      ((d / 2 : ℝ) : ℂ) * (((count n * coord P.eval (w.1,w.2,false) z : ℝ) : ℂ) +
        Complex.I * ((count n * coord P.eval (w.1,w.2,true) z : ℝ) : ℂ)) := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [particle_commutator, vacuum_derivative, vacuum_derivative]
  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  push_cast
  ring

#print axioms particle
#print axioms particle_zero
#print axioms particle_gram
#print axioms particle_commutator
#print axioms vacuum_derivative
#print axioms particle_response

end ADM.Split.ShiftNoise
