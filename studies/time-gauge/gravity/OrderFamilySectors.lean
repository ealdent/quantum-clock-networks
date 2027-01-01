import OrderFamilyWords
import OrderFamilyBoundary
import OrderFamilyVacuumExcited
import ShapeSectorFaithful
import MellinCov

/-! # Two nonzero all-order sectors for every interacting branch -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

open Mellin

def vacuumRead (B : Theory) (z : Q) : Reading (ground B) where
  value p := (p 0).val z
  add _ _ := rfl
  scale _ {_} _ := rfl
  drop {p} e := by rw [(ground_null_iff B _).mp e]; rfl

def clockRead (B : Theory) {z : Q} (hz : ShapeTime.Regular z) : Reading (excited B) where
  value p := readPower (alpha B.m (rateH B.c)) z p
  add h k := readPower_add _ hz h k
  scale a {_} h := readPower_smul _ hz a h
  drop := by
    rintro p ⟨q,h,rfl⟩
    exact readPower_shift _ hz h

def rotate (B : Theory) (t : ℝ) :=
  Complex.exp (Complex.I * (B.m:ℂ) * (t:ℂ) / (rateH B.c:ℂ))

theorem rotate_norm (B : Theory) (t : ℝ) : ‖rotate B t‖ = 1 := by
  simp [rotate,Complex.norm_exp,Complex.div_re]

theorem vacuum_at (B : Theory) (p : E) (z : Q) (t : ℝ) :
    (vacuumRead B z).run p t = (p 0).val (path z t) := by
  change (sweep (ground B).base t p 0).val z = _
  rw [sweep_at,ground_base,neg_zero,amp,char_const,one_smul,pre_at]

theorem clock_at (B : Theory) {z : Q} (hz : ShapeTime.Regular z)
    (hp : p ∈ (excited B).space) (t : ℝ) :
    (clockRead B hz).run p t =
      rotate B t * readPower (excited B).α (path z t) p :=
  readPower_sweep B.m B.speed hz t hp

theorem excited_holds (B : Theory) : Holds (excited B) 2 (insertion 1) :=
  ⟨.term le_rfl ⟨(excited_pure B 1).block,insertion_spatial⟩,excited_small B⟩

theorem both (B : Theory) :
    (∃ f, Series (ground B) (constantWave seed) f) ∧
    (∃ g, Series (excited B) (insertion 1) g) :=
  ⟨(ground_holds B).series,(excited_holds B).series⟩

theorem clock_nontrivial {g : ℕ → E} (h : Series (excited B) (insertion 1) g) (i : ℕ) :
    ¬ Small (excited B) 1 (g i) := by
  have e := h.coherent (Nat.zero_le i)
  rw [h.origin] at e
  exact excited_not_small B one_ne_zero (e.small.weaken (by norm_num [degree]))

#print axioms rotate_norm
#print axioms vacuum_at
#print axioms clock_at
#print axioms both
#print axioms clock_nontrivial
end Family
end Order

end ADM.Quantum.Response
