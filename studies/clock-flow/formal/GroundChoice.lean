import ClockFlow.GroundRegister

/-! A unique register ray can be obtained by maximizing one
state probability. A scalar-weighted single operator is exceptional. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexConjugate
variable {I L : Type*}

def Multiple (K : L → Obs I) := ¬ ∃ (z : L → ℂ) (V : Obs I), ∀ l, K l = z l • V

variable [DecidableEq I] [Fintype I] [Fintype L]

def code (K : L → Obs I) : Obs (Joint I L) := plane (blank I L) (output K)

def Maximum (G : Obs (L × I)) (v : L → ℂ) :=
  bracket v v = 1 ∧ ∀ w, bracket w w = 1 →
    (2*mass G (port I w)).re ≤ (2*mass G (port I v)).re

theorem plane_mass {J : Type*} [Fintype J] {X Y : Matrix J I ℂ}
    (h : Images X Y) : 2*mass (plane X Y) X = size I := by
  rw [mass,(balanced h).2.1,trace_smul,smul_eq_mul,trace_one,size]
  ring

omit [DecidableEq I] in
theorem mass_real {J : Type*} [Fintype J] {G : Obs J}
    (h : G.IsHermitian) (Z : Matrix J I ℂ) : (2*mass G Z).im = 0 := by
  have g : conj (2*mass G Z) = 2*mass G Z := by
    rw [map_mul,map_ofNat,mass,starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,
      conjTranspose_mul,conjTranspose_conjTranspose,h.eq,← Matrix.mul_assoc]
  have t := congrArg Complex.im g
  rw [Complex.conj_im] at t
  linarith

variable {K : L → Obs I}

omit [Fintype L] in
theorem detected (a : Multiple K) (z : Option L → ℂ) (V : Obs I) :
    output K ≠ port I z * V := by
  intro h
  apply a
  refine ⟨fun l => z (some l),V,fun l => ?_⟩
  ext i j : 1
  have g := congrArg (fun T : Matrix (Joint I L) I ℂ => T (some l,i) j) h
  simpa [branch_row,port,Matrix.mul_apply,one_apply,mul_ite,ite_mul] using g

theorem anchor_unit (L : Type*) [Fintype L] : bracket (anchor L) (anchor L) = 1 := by
  simp [bracket,Fintype.sum_option,at_blank,off_blank]

theorem unique_half [Nonempty I] (h : Complete K) (t : ∀ l, trace (K l) = 0)
    (a : Multiple K) {v : Option L → ℂ} (u : bracket v v = 1)
    (f : 2*mass (code K) (port I v) = size I) : v = v none • anchor L := by
  have q := alternative (images h) (port_unit u) (selected v) (zero_trace t v) f
  rcases q with b|⟨V,b⟩
  · rw [← anchor_blank] at b
    exact port_inj b
  rw [← anchor_blank,port_sub] at b
  exact False.elim (detected a _ V b)

variable [Nonempty I]

theorem anchor_wins (h : Complete K) (t : ∀ l, trace (K l) = 0) :
    Maximum (code K) (anchor L) := by
  refine ⟨anchor_unit L,fun w b => ?_⟩
  rw [anchor_blank,code,plane_mass (images h)]
  exact upper (images h) (port_unit b) (selected w) (zero_trace t w)

theorem wins_only (h : Complete K) (t : ∀ l, trace (K l) = 0) (a : Multiple K)
    {v : Option L → ℂ} (m : Maximum (code K) v) : v = v none • anchor L := by
  apply unique_half h t a m.1
  have w := anchor_wins h t
  have l := le_antisymm (w.2 v m.1) (m.2 _ w.1)
  rw [anchor_blank,code,plane_mass (images h)] at l
  apply Complex.ext l
  rw [mass_real (plane_herm _ _),size,Complex.natCast_im]

end ClockFlow.GroundRelation
