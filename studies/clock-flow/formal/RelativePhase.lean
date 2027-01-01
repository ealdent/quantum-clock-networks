import ClockFlow.RelativeAssembly

/-! Rotating only the reference basis acts on the logical space
by a phase on the ground block. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

def spin (G : Obs J) (z : ℂ) := 1 + (z-1) • G
def frame (G : Obs J) (z : ℂ) := mark G * spin G z

theorem phase_mul (g : legal G) (z w : ℂ) :
    spin G z * spin G w = spin G (z*w) := by
  rw [spin,spin,spin,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,g.2]
  module

omit [Fintype J] in
theorem phase_adj (h : G.IsHermitian) (z : ℂ) :
    (spin G z)ᴴ = spin G (conj z) := by simp [spin,h.eq]

theorem phase_iso (g : legal G) {z : ℂ} (u : conj z * z = 1) :
    Reversible (spin G z) := by
  have e : (spin G z)ᴴ * spin G z = 1 := by
    rw [phase_adj g.1,phase_mul g,u,spin,sub_self,zero_smul,add_zero]
  exact ⟨e,Matrix.mul_eq_one_comm.mp e⟩

theorem reoriented (g : legal G) (z : ℂ) (x : Bool × J) (j : J) :
    frame G z x j = (if x.1 then z else 1) * mark G x j := by
  have k : pin G x.1 * spin G z = (if x.1 then z else 1) • pin G x.1 := by
    rw [spin,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
    cases x.1
    · change 1-G+(z-1) • ((1-G)*G) = (1:ℂ) • (1-G)
      rw [Matrix.sub_mul,Matrix.one_mul,g.2,sub_self,smul_zero,add_zero,one_smul]
    change G+(z-1) • (G*G) = z • G
    rw [g.2]
    module
  exact congrArg (fun A : Obs J => A x.2 j) k

theorem frame_iso (g : legal G) {z : ℂ} (u : conj z * z = 1) :
    (frame G z)ᴴ * frame G z = 1 := by
  rw [frame,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (mark G)ᴴ,
    marked_iso g,Matrix.one_mul,(phase_iso g u).1]

theorem all_charges (g : legal G) (z : ℂ) :
    balanceCharge G * frame G z = 0 := by
  rw [frame,← Matrix.mul_assoc,charge_fixed g,Matrix.zero_mul]

theorem frame_overlap (g : legal G) (w z : ℂ) :
    (frame G w)ᴴ * frame G z = spin G (conj w*z) := by
  rw [frame,frame,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (mark G)ᴴ,
    marked_iso g,Matrix.one_mul,phase_adj g.1,phase_mul g]

end ClockFlow.RelativeCode
