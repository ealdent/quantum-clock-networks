import ADMBracket
import PeriodicSpace

/-!
# Smooth periodic tests for the two independent ADM residuals

Theorem bracket itself has no symmetry or flatness hypothesis. Flat
three-torus data suffice to test necessity because the required identity
is universal over initial data. The average is the actual normalized
integral over a period cell, with the Stokes theorem from PeriodicSpace.
-/
noncomputable section
namespace ADM.Torus
open TorusSpace Metric Finset
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

def cell : Integral chart := ⟨avg, stokes⟩

def flat : Metric chart where
  q := delta
  b := delta
  v := 1
  w := 1
  G := 0
  sq := delta_sym
  sb := delta_sym
  inverse := delta_act _
  volume := one_mul _
  torsion := by intros; rfl
  metric := by intro k i j; simp [delta, apply_ite]
  parallel := by intro k; simp

abbrev f := sn 0
abbrev c := cs 0

theorem avg_sq : avg (c ^ 2) = 1/2 := by
  have h := congrArg avg (circle 0)
  rw [map_add, avg_one] at h
  have h' := stokes 0 (sn 0 * cs 0)
  simp only [Derivation.leibniz, smul_eq_mul, d_sn, d_cs, if_true, ← pow_two, map_add] at h'
  have e : sn 0 * (-sn 0) = -(sn 0 ^ 2) := by
    apply eval_ext
    intro x
    simp [pow_two]
  rw [e, map_neg] at h'
  unfold c
  linarith

theorem grad_f : grad chart f = ![c,0,0] := by
  funext i
  fin_cases i <;> simp [grad, f, c, d_sn]

theorem w_f : wedge chart 1 f = ![c,0,0] := by
  have e : grad chart 1 = 0 := funext fun _ => Derivation.map_one_eq_zero _
  simp [wedge, grad_f, e]

theorem flat_apply (X : Vec R) : applyVec flat.b X = X := by
  funext i
  simp [flat, applyVec, delta]

theorem trace_test (z : State R) (k : ℝ) (hz : flat.tau z = constR R k + f) :
    flat.traceTest z cell 1 f = 1/2 := by
  have e : grad chart (flat.w * flat.tau z) = grad chart f := by
    funext i
    rw [hz, show flat.w = 1 from rfl, one_mul]
    simp only [grad, map_add, d_const, zero_add]
  rw [traceTest, traceGradient, e, flat_apply, grad_f, w_f]
  simpa [cell, flat, dot, Fin.sum_univ_three, pow_two] using avg_sq

theorem matter_test (z : State R) (hf : z.φ = f) (hr : z.ρ = 1) :
    flat.matterTest z cell 1 f = 1/2 := by
  rw [matterTest, hr, hf, w_f, flat_apply, grad_f, one_mul]
  simpa [cell, dot, Fin.sum_univ_three, pow_two] using avg_sq

/-- A symmetric momentum matrix, admitting transverse pressure and shear. -/
def block (d x y s : R) : Tensor R := ![![d,0,0], ![0,x,s], ![0,s,y]]

def data (d x y s φ ρ : R) : State R where
  P := block d x y s
  sym := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  φ := φ
  ρ := ρ
  V := 0
  Vφ := 0

theorem tau_data (d x y s φ ρ : R) : flat.tau (data d x y s φ ρ) = d+x+y := by
  rw [tau, show flat.q = delta from rfl, pair_delta]
  simp [diag, data, block, Fin.sum_univ_three]

theorem flat_curvature : flat.ric = 0 := by
  simp [flat, ric, ricci, jac, dT, trace, diag, slice, zero_act, pair]

theorem energy_data (d x y s φ ρ : R) (p : Coupling) :
    flat.energy (data d x y s φ ρ) p =
      d^2 + x^2 + y^2 + 2*s^2 - constR R p.lam * (d+x+y)^2 + 2 * constR R p.Λ +
        half R * (constR R p.A * ρ^2 + constR R p.B * dot (grad chart φ) (grad chart φ)) := by
  rw [energy, kinetic, flat_curvature, tau_data, normGrad, pair_outer, flat_apply]
  simp only [show flat.q = delta from rfl, delta_both, show flat.w = 1 from rfl,
    show flat.v = 1 from rfl, data]
  simp [pair, block, Fin.sum_univ_three]
  ring

theorem div_block (d x y s : R) :
    flat.divP (block d x y s) =
      ![chart.d 0 d, chart.d 1 x + chart.d 2 s, chart.d 1 s + chart.d 2 y] := by
  funext i
  fin_cases i <;> simp [flat, divP, divT, block, top, pair, Fin.sum_univ_three]

/-- Off-shell closure for all data and lapses. -/
def Strong (p : Coupling) : Prop :=
  ∀ (g : Metric chart) (z : State R) (N M : R),
    g.canonicalBracket z p cell N M = g.D z cell (g.metricShift N M)

/-- Vanishing on all data satisfying the two constraints, with a
massless scalar and no potential. -/
def Weak (p : Coupling) : Prop :=
  ∀ (g : Metric chart) (z : State R), z.V = 0 → z.Vφ = 0 → g.Constrained z p cell →
    ∀ N M : R, g.canonicalBracket z p cell N M = 0

theorem strong_iff (p : Coupling) :
    Strong p ↔ p.lam = 1/2 ∧ p.A * p.B = 1 := by
  constructor
  · intro h
    let a := data 0 f 0 0 0 0
    let b := data 0 0 0 0 f 1
    have ht := trace_test a 0 (by simp [a, tau_data, constR])
    have hm := matter_test b rfl rfl
    have z₁ : flat.matterTest a cell 1 f = 0 := by simp [matterTest, a, data]
    have z₂ : flat.traceTest b cell 1 f = 0 := by
      have zero : grad chart 0 = 0 := funext fun _ => map_zero _
      simp [traceTest, traceGradient, b, tau_data, flat_apply, zero, dot]
    have e := h flat a 1 f
    have e' := h flat b 1 f
    rw [bracket, ht, z₁] at e
    rw [bracket, hm, z₂] at e'
    constructor <;> linarith
  · rintro ⟨hl,hs⟩ g z N M
    exact g.einstein z p cell N M hl hs

#print axioms avg_sq
#print axioms trace_test
#print axioms matter_test
#print axioms energy_data
#print axioms div_block
#print axioms strong_iff
end ADM.Torus
