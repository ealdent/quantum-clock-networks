import GowdyOperatorSeed

/-!
# A common invariant test space for position and momentum

Each expression is interpreted by a smooth wavefunction. Equality of
readings in Lebesgue L² implies pointwise equality of those functions.
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl
open scoped InnerProductSpace
set_option maxHeartbeats 1020000

inductive Packet where
  | atom (q p : ℝ)
  | add (f g : Packet)
  | scale (c : ℂ) (f : Packet)
  | Q (f : Packet)

namespace Packet

def ψ : Packet → ℝ → ℂ
  | .atom q p => seed q p
  | .add f g => fun x => f.ψ x + g.ψ x
  | .scale c f => fun x => c * f.ψ x
  | .Q f => fun x => (x:ℂ) * f.ψ x

def D : Packet → Packet
  | .atom q p => .add (.scale (label q p) (.atom q p)) (.scale (-1) (.Q (.atom q p)))
  | .add f g => .add (D f) (D g)
  | .scale c f => .scale c (D f)
  | .Q f => .add f (.Q (D f))

def P (f : Packet) := scale (-Complex.I) (D f)

theorem smooth (f : Packet) (x : ℝ) : HasDerivAt f.ψ (f.D.ψ x) x := by
  induction f with
  | atom q p =>
    convert seed_deriv q p x using 1
    simp only [D,ψ]
    ring
  | add f g h k => exact h.add k
  | scale c f h => exact h.const_mul c
  | Q f h =>
    convert (hasDerivAt_id' x).ofReal_comp.mul h using 1
    simp only [D,ψ,Complex.ofReal_one,one_mul]

theorem continuous (f : Packet) : Continuous f.ψ :=
  continuous_iff_continuousAt.mpr fun x => (f.smooth x).continuousAt

theorem weighted (f : Packet) (n : ℕ) :
    MemLp (fun x : ℝ => (x:ℂ)^n * f.ψ x) 2 volume := by
  induction f generalizing n with
  | atom q p => exact weight_seed q p n
  | add f g h k =>
    exact ((h n).add (k n)).ae_eq (ae_of_all _ fun x => (mul_add _ _ _).symm)
  | scale c f h =>
    exact ((h n).const_mul c).ae_eq (ae_of_all _ fun x => mul_left_comm _ _ _)
  | Q f h =>
    apply (h (n+1)).ae_eq
    filter_upwards with x
    simp only [ψ,pow_succ,mul_assoc]

theorem mem (f : Packet) : MemLp f.ψ 2 volume := by
  simpa only [pow_zero,one_mul] using f.weighted 0

def read (f : Packet) : H := f.mem.toLp _

theorem read_ae (f : Packet) : ⇑f.read =ᵐ[volume] f.ψ := f.mem.coeFn_toLp

theorem read_eq {f g : Packet} : f.read = g.read ↔ f.ψ = g.ψ := by
  constructor
  · intro h
    exact (f.continuous.ae_eq_iff_eq volume g.continuous).mp
      (f.read_ae.symm.trans (by rw [h]; exact g.read_ae))
  · intro h
    exact Lp.ext (f.read_ae.trans (by rw [h]; exact g.read_ae.symm))

theorem read_atom (q p : ℝ) : (atom q p).read = W q p vacuum :=
  Lp.ext ((atom q p).read_ae.trans (seed_ae q p).symm)

theorem read_add (f g : Packet) : (add f g).read = f.read + g.read := by
  apply Lp.ext
  filter_upwards [(add f g).read_ae,Lp.coeFn_add f.read g.read,f.read_ae,g.read_ae]
    with x ha hb hf hg
  simp only [ha,hb,Pi.add_apply,hf,hg,ψ]

theorem read_scale (c : ℂ) (f : Packet) : (scale c f).read = c • f.read := by
  apply Lp.ext
  filter_upwards [(scale c f).read_ae,Lp.coeFn_smul c f.read,f.read_ae] with x ha hb hf
  simp only [ha,hb,Pi.smul_apply,hf,ψ,smul_eq_mul]

theorem read_Q (f : Packet) : ⇑f.Q.read =ᵐ[volume] fun x : ℝ => (x:ℂ) * f.read x := by
  filter_upwards [f.Q.read_ae,f.read_ae] with x hx h
  rw [hx,h]
  rfl

theorem read_P (f : Packet) :
    ⇑f.P.read =ᵐ[volume] fun x => -Complex.I * deriv f.ψ x := by
  filter_upwards [f.P.read_ae] with x hx
  rw [hx,(f.smooth x).deriv]
  rfl

theorem Q_congr {f g : Packet} (h : f.read = g.read) : f.Q.read = g.Q.read := by
  apply read_eq.mpr
  simp only [ψ,read_eq.mp h]

theorem D_congr {f g : Packet} (h : f.read = g.read) : f.D.read = g.D.read := by
  apply read_eq.mpr
  funext x
  rw [← (f.smooth x).deriv,← (g.smooth x).deriv,read_eq.mp h]

theorem P_congr {f g : Packet} (h : f.read = g.read) : f.P.read = g.P.read := by
  simp only [P,read_scale,D_congr h]

end Packet
#print axioms Packet.smooth
#print axioms Packet.weighted
#print axioms Packet.mem
#print axioms Packet.read_ae
#print axioms Packet.read_eq
#print axioms Packet.read_atom
#print axioms Packet.read_add
#print axioms Packet.read_scale
#print axioms Packet.read_Q
#print axioms Packet.read_P
#print axioms Packet.Q_congr
#print axioms Packet.D_congr
#print axioms Packet.P_congr
end ADM.Gowdy.Operator
