import OrderFamilyRay

/-! # The leading boundary value and the measured subleading coefficients -/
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

variable {f g : ℕ → E}

theorem Series.read (h : Series S p f) (c : Block S 0 p) (L : Reading S) (i : ℕ) :
    Tendsto (L.run (f i)) atTop (𝓝 (L.value p)) := by
  have d := h.coherent (Nat.zero_le i)
  have d' : Exact S (degree 0) (f i - p) := by rw [←h.origin]; exact d
  have a := d'.small.vanish L (deg_pos 0)
  have b := (h.solves i).terms.small.mem
  suffices k : ∀ t, L.run (f i - p) t = L.run (f i) t - L.value p by
    have a' := a.congr' (Eventually.of_forall k)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using a'.norm)
  intro t
  rw [L.run_sub b c.mem,c.run,amp,char_const,one_mul]

theorem Series.correction (h : Series S p f) (L : Reading S) (i : ℕ) (t : ℝ) :
    L.run (f (i+1)) t = L.run (f i) t - amp (degree i) t * L.value (f i - f (i+1)) := by
  have u := (h.step i).run L t
  rw [L.run_sub (h.solves i).terms.small.mem (h.solves (i+1)).terms.small.mem] at u
  rw [←u,sub_sub_cancel]

theorem Series.same (h : Series S p f) (b : Series S q g) (e : p-q ∈ S.null)
    (L : Reading S) (i : ℕ) (t : ℝ) : L.run (f i) t = L.run (g i) t := by
  apply L.equal (S.scale t _ (h.solves i).terms.small.mem) (S.scale t _ (b.solves i).terms.small.mem)
  rw [←map_sub]
  exact S.sweep_null _ _ (h.unique b e i)

#print axioms Series.read
#print axioms Series.correction
#print axioms Series.same
end Family
end Order

end ADM.Quantum.Response
