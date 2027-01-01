import GowdyCrossVolumeFormChart

/-! # Shifted wave variables and their log-area generator -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Real Cauchy Canonical
open ArealForm (u)
open ArealReduction (piAt)
open ArealCanonical (Q P)
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def shiftedQ (L : ℝ) (φ : Field) (z : ℝ × ℝ) := φ z + log L

def shiftedP (ε L : ℝ) (φ : Field) (z : ℝ × ℝ) := ε*L*(u φ z - 1)

def radiation (R q p a b w : ℝ) :=
  p^2 + R^2 * (a^2 + exp (-(2*q)) * b^2) + exp (2*q) * w^2

def hamiltonian (k R q p a b w : ℝ) :=
  p - 3*k/(8*π) + (2*π/k) * radiation R q p a b w

def logGenerator (ε L : ℝ) (φ ψ : Field) (z : ℝ × ℝ) :=
  hamiltonian (4*π*ε*L) (L*z.1) (shiftedQ L φ z) (shiftedP ε L φ z)
    (dx φ z) (M ε L φ ψ z) (dx ψ z)

variable {ε L R m n : ℝ} {φ ψ γ δ : Field} {d j : Data}

theorem shiftedQ_eq (h : Slice ε L R φ ψ d j) (hR : 0 < R) (x : ℝ) :
    shiftedQ L φ (R/L,x) = position R d x + log L := by
  rw [shiftedQ,position_eq h hR]

theorem shiftedP_eq (h : Slice ε L R φ ψ d j) (hR : 0 < R) (x : ℝ) :
    shiftedP ε L φ (R/L,x) = impulse R d x - ε*L*(position R d x/2 + 1) := by
  rw [shiftedP,position_eq h hR,impulse_eq h hR]
  ring

theorem shiftedQ_dx (hφ : Regular φ) (L : ℝ) {z : ℝ × ℝ} (hz : 0 < z.1) :
    dx (shiftedQ L φ) z = dx φ z := ((hφ.x z hz).add_const (log L)).deriv

theorem radiation_nonneg (R q p a b w : ℝ) : 0 ≤ radiation R q p a b w := by
  unfold radiation
  positivity

theorem hamiltonian_rate {k : ℝ} (hk : k ≠ 0) (R q p a b w : ℝ) :
    HasDerivAt (fun c => hamiltonian c R q p a b w)
      (-(3/(8*π)) - (2*π/k^2) * radiation R q p a b w) k := by
  have hi := hasDerivAt_id' k
  have h₁ := (((hi.const_mul 3).div_const (8*π)).const_sub p)
  have h₂ := ((hasDerivAt_const k (2*π)).div hi hk).mul_const (radiation R q p a b w)
  refine (h₁.add h₂).congr_deriv ?_
  ring

private theorem normalize_k (hε : ε^2 = 1) (hL : 0 < L) (R q p a b w : ℝ) :
    hamiltonian (4*π*ε*L) R q p a b w =
      p - 3*ε*L/2 + ε/(2*L) * radiation R q p a b w := by
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  have hp := pi_pos
  have h₁ : 2*π/(4*π*ε*L) = ε/(2*L) := by field_simp; nlinarith
  rw [hamiltonian,h₁]
  field_simp
  ring

theorem logGenerator_eq (hε : ε^2 = 1) (hL : 0 < L) (φ ψ : Field)
    {z : ℝ × ℝ} (hz : 0 < z.1) :
    logGenerator ε L φ ψ z = ε * L * (z.1 * density φ ψ z - 2) := by
  have he : exp (2 * shiftedQ L φ z) = exp (2*φ z) * L^2 := by
    rw [shiftedQ,mul_add,exp_add,two_mul (log L),exp_add,exp_log hL,sq]
  have hp := exp_pos (2*φ z)
  rw [logGenerator,normalize_k hε hL,radiation,exp_neg,he]
  simp only [shiftedP,M,v,u,density,weight,Gowdy.energy,mul_pow,hε,one_mul]
  field_simp
  ring

theorem logGenerator_on_solution (hε : ε^2 = 1) (hL : 0 < L)
    (he : Equations φ ψ γ) {z : ℝ × ℝ} (hz : 0 < z.1) :
    logGenerator ε L φ ψ z = ε * L * (z.1 * dt γ z - 2) := by
  rw [logGenerator_eq hε hL φ ψ hz,(he _ hz).2.2.1]

theorem logGenerator_cont (hε : ε^2 = 1) (hL : 0 < L)
    (he : Equations φ ψ γ) (hγ : Regular γ) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x => logGenerator ε L φ ψ (t,x)) := by
  have hc : Continuous (fun x => dt γ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hγ.xt (t,x) ht).continuousAt
  simp_rw [fun x => logGenerator_on_solution hε hL he (z := (t,x)) ht]
  exact continuous_const.mul ((continuous_const.mul hc).sub continuous_const)

#print axioms shiftedQ
#print axioms shiftedP
#print axioms radiation
#print axioms hamiltonian
#print axioms logGenerator
#print axioms shiftedQ_eq
#print axioms shiftedP_eq
#print axioms shiftedQ_dx
#print axioms radiation_nonneg
#print axioms hamiltonian_rate
#print axioms logGenerator_eq
#print axioms logGenerator_on_solution
#print axioms logGenerator_cont

end ADM.Gowdy.Cross.VolumeForm
