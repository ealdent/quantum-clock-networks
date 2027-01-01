import ScalarWardMixed
import JetWardLimitReadout

/-! # Operator consequences, with no caps even on the commutator outputs -/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

variable (A : Scheme E)

def one : LineNet E := fun n => ((A n).H.flip (A n).seed)

def two : PairNet E := fun n =>
  LinearMap.mk₂ ℝ (fun f g => (A n).bracket f g (A n).seed)
    (by intros; simp [Stage.bracket_apply]; abel)
    (by intros; simp [Stage.bracket_apply,smul_sub])
    (by intros; simp [Stage.bracket_apply]; abel)
    (by intros; simp [Stage.bracket_apply,smul_sub])

def three : TripleNet E := fun n =>
  LinearMap.mk₂ ℝ (fun f g => ((A n).bracket f g).comp (one A n))
    (by intros; ext; simp [Stage.bracket_apply]; abel)
    (by intros; ext; simp [Stage.bracket_apply,smul_sub])
    (by intros; ext; simp [Stage.bracket_apply]; abel)
    (by intros; ext; simp [Stage.bracket_apply,smul_sub])

def pairWord : PairNet E := fun n =>
  LinearMap.mk₂ ℝ (fun f g => (A n).H f (one A n g))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def tripleWord : TripleNet E := fun n =>
  LinearMap.mk₂ ℝ (fun f g => ((A n).H f * (A n).H g).comp (one A n))
    (by intros; ext; simp) (by intros; ext; simp)
    (by intros; ext; simp) (by intros; ext; simp)

variable {A}

theorem seed (hs : Diag₁ (one A)) (f : R) :
    Fades (fun n => (A n).H f (A n).seed) := hs.vanish f

theorem bracket (hs : ∀ X, Diag₂ (two A) X) (f g : R) :
    Fades (fun n => (A n).bracket f g (A n).seed) := pair hs f g

theorem signal (hs : Diag₃ (three A)) (f g h : R) :
    Fades (fun n => (A n).signal f g h) := hs.vanish f g h

namespace Weak

theorem single (hs : Weak A 1) (f : R) :
    Fades (fun n => (A n).H f (A n).seed) := by
  apply seed _ f
  intro X v
  obtain ⟨_,hd⟩ := hs X
  exact hd.diag (hd.letter v)

theorem double (hs : Weak A 2) (f g : R) :
    Fades (fun n => (A n).H f ((A n).H g (A n).seed)) := by
  suffices hh : ∀ X, Diag₂ (pairWord A) X from pair hh f g
  intro X v w
  obtain ⟨_,hd⟩ := hs X
  exact hd.diag ((hd.letter v).mul (hd.letter w) (by decide))

theorem triple (hs : Weak A 3) (f g h : R) :
    Fades (fun n => (A n).H f ((A n).H g ((A n).H h (A n).seed))) := by
  suffices hh : Diag₃ (tripleWord A) from hh.vanish f g h
  intro X v w z
  obtain ⟨_,hd⟩ := hs X
  have hv := hd.diag (((hd.letter v).mul (hd.letter w) (by decide)).mul (hd.letter z) (by decide))
  rw [add_mul] at hv
  exact hv

theorem seed_bracket (hs : Weak A 2) (f g : R) :
    Fades (fun n => (A n).bracket f g (A n).seed) :=
  (hs.double f g).sub (hs.double g f)

theorem excited (hs : Weak A 3) (f g h : R) :
    Fades (fun n => (A n).signal f g h) :=
  (hs.triple f g h).sub (hs.triple g f h)

end Weak

theorem reads {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (hs : Diag₃ (three A)) (f g h : R) {z : Z} {S : Set Z}
    (ht : ∀ x ∈ S, ∃ y : ∀ n, E n, Capped y ∧
      Tendsto (fun n => ⟪y n,(A n).signal f g h⟫_ℝ)
        atTop (𝓝 ⟪x,z⟫_ℝ))
    (hz : z ∈ closure (Submodule.span ℝ S : Set Z)) : z = 0 :=
  inner_self_eq_zero.mp ((signal hs f g h).read ht z hz)

#print axioms bracket
#print axioms signal
#print axioms Weak.double
#print axioms Weak.triple
#print axioms Weak.excited
#print axioms reads
end ADM.Quantum.ScalarWard
