import NormalWaveShift

/-! # The two vector fields whose bracket translates the scalar -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

def slide (f : R) := region.shift (pack (0,region.constant f))

def xL := region.shift (pack ((fun i j =>
    constR L (-1/2) * metric.v * metric.q i j),0))

def xQ (f : R) := region.shift (pack (0,half L * metric.w * region.constant f))

theorem slide_X (z : Q) (f : R) : (slide f).X z = pack (0,f) := by
  funext j
  cases j with
  | none => exact Region.read_const _ _ _
  | some p => exact map_zero (region.read z)

theorem slide_dX (z : Q) (f : R) (v : Fields J) : (slide f).dX z v = 0 := by
  funext j
  cases j with
  | none => exact Region.velocity_const _ _ _ _
  | some p => simpa only [map_zero] using region.velocity_const z v 0

theorem xL_X (z : Q) : xL.X z = step squareDensity z := by
  rw [stepL]
  funext j
  cases j with
  | none => exact map_zero (region.read z)
  | some p =>
    change region.read z (constR L (-1/2) * metric.v * metric.q p.1 p.2) =
      ((-1/4:ℝ) • (2*(g z).v)) * (g z).q p.1 p.2
    rw [map_mul,map_mul,read_q,read_v,show region.read z (constR L (-1/2)) =
      constR R (-1/2) from (region.read z).commutes _]
    apply eval_ext
    intro x
    simp only [map_mul,map_smul,smul_eq_mul,map_ofNat]
    rw [show eval x (constR R (-1/2)) = -1/2 from rfl]
    ring

theorem xQ_X (f : R) (z : Q) : (xQ f).X z = step (fieldTest f) z := by
  rw [step,kernel_A,scalar_mom,unpack_pack,Symbol.A_eq]
  simp only [Symbol.K,both_act,zero_act,act_zero,ADM.pair_zero,mul_zero,zero_smul,
    sub_zero,smul_zero,one_mul]
  funext j
  cases j with
  | some p => exact map_zero (region.read z)
  | none =>
    change region.read z (half L * metric.w * region.constant f) = _
    rw [map_mul,map_mul,read_w,Region.read_const,show region.read z (half L) = half R from
      (region.read z).commutes _]
    rfl

theorem vertical_v (z : Q) (f : R) : region.velocity z metric.v (pack (0,f)) = 0 := by
  rw [velocity_v,project_pack _ (fun _ _ => rfl),unpack_pack]
  simp only [both_act,zero_act,act_zero,Metric.dv,ADM.pair_zero,mul_zero]

theorem vertical_w (z : Q) (f : R) : region.velocity z metric.w (pack (0,f)) = 0 := by
  rw [velocity_w,project_pack _ (fun _ _ => rfl),unpack_pack]
  simp only [both_act,zero_act,act_zero,Metric.dw,ADM.pair_zero,mul_zero,neg_zero]

theorem xL_dX (z : Q) (f : R) : xL.dX z (pack (0,f)) = 0 := by
  funext j
  cases j with
  | none => simpa only [map_zero] using region.velocity_const z (pack (0,f)) 0
  | some p =>
    change region.velocity z (constR L (-1/2) * metric.v * metric.q p.1 p.2) (pack (0,f)) = 0
    rw [Region.velocity_mul,Region.velocity_mul,Region.velocity_real,vertical_v,velocity_q,
      project_pack _ (fun _ _ => rfl),unpack_pack]
    simp

theorem xQ_dX (z : Q) (f : R) : (xQ f).dX z (xL.X z) = (3/8:ℝ) • (slide f).X z := by
  rw [slide_X,xL_X]
  funext j
  cases j with
  | some p =>
    change region.velocity z 0 (step squareDensity z) = (3/8:ℝ) • (0:R)
    rw [smul_zero]
    simpa only [map_zero] using region.velocity_const z (step squareDensity z) 0
  | none =>
    change region.velocity z (half L * metric.w * region.constant f) (step squareDensity z) =
      (3/8:ℝ) • f
    rw [Region.velocity_mul,Region.velocity_mul,Region.velocity_const,raise_w,Region.read_const,
      show region.velocity z (half L) _ = 0 from region.velocity_real z _ _,
      show region.read z (half L) = half R from (region.read z).commutes _]
    apply eval_ext
    intro x
    simp only [map_mul,map_add,map_smul,smul_eq_mul,map_zero,map_one]
    rw [show eval x (half R) = 1/2 from rfl]
    ring
#print axioms slide_X
#print axioms slide_dX
#print axioms xL_X
#print axioms xQ_X
#print axioms vertical_v
#print axioms vertical_w
#print axioms xL_dX
#print axioms xQ_dX
end ADM.Quantum.NormalField
