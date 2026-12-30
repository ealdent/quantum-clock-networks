import ModularTime.GowRay

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

set_option maxHeartbeats 1000000
def A (r : ℝ) := 1 + (-9/128)*r^2 + (3675/32768)*r^4 + (-2401245/4194304)*r^6
def B (r : ℝ) := (-1/8)*r + (75/1024)*r^3 + (-59535/262144)*r^5
def C (r : ℝ) := (1/8)*r + (69/1024)*r^3 + (-58065/262144)*r^5 + (7203735/2097152)*r^7
def D (r : ℝ) := 1 + (7/128)*r^2 + (-3525/32768)*r^4 + (2361555/4194304)*r^6

def residue : ℝ := 405810405/16777216

theorem dA {z : ℝ} (p : 0 < z) (u : 0 < h) :
    HasDerivAt (fun x => A (h/x)) ((C (h/z)+B (h/z))/h) z := by
  have e := ratio h p
  convert ((((hasDerivAt_const z (1:ℝ)).add
      (HasDerivAt.const_mul (-9/128) (e.fun_pow 2))).add
      (HasDerivAt.const_mul (3675/32768) (e.fun_pow 4))).add
      (HasDerivAt.const_mul (-2401245/4194304) (e.fun_pow 6))) using 1
  norm_num [B,C]
  field_simp
  ring

theorem dB {z : ℝ} (p : 0 < z) (u : 0 < h) :
    HasDerivAt (fun x => B (h/x)) ((D (h/z)-A (h/z))/h) z := by
  have e := ratio h p
  convert (((HasDerivAt.const_mul (-1/8) e).add
      (HasDerivAt.const_mul (75/1024) (e.fun_pow 3))).add
      (HasDerivAt.const_mul (-59535/262144) (e.fun_pow 5))) using 1
  norm_num [A,D]
  field_simp
  ring

theorem dC {z : ℝ} (p : 0 < z) (u : 0 < h) :
    HasDerivAt (fun x => C (h/x)) ((D (h/z)-q h z*A (h/z)-residue*(h/z)^8)/h) z := by
  have e := ratio h p
  convert ((((HasDerivAt.const_mul (1/8) e).add
      (HasDerivAt.const_mul (69/1024) (e.fun_pow 3))).add
      (HasDerivAt.const_mul (-58065/262144) (e.fun_pow 5))).add
      (HasDerivAt.const_mul (7203735/2097152) (e.fun_pow 7))) using 1
  norm_num [A,D,q,residue]
  field_simp
  ring

theorem dD {z : ℝ} (p : 0 < z) (u : 0 < h) :
    HasDerivAt (fun x => D (h/x)) ((-C (h/z)-q h z*B (h/z))/h) z := by
  have e := ratio h p
  convert ((((hasDerivAt_const z (1:ℝ)).add
      (HasDerivAt.const_mul (7/128) (e.fun_pow 2))).add
      (HasDerivAt.const_mul (-3525/32768) (e.fun_pow 4))).add
      (HasDerivAt.const_mul (2361555/4194304) (e.fun_pow 6))) using 1
  norm_num [B,C,q]
  field_simp
  ring

end ModularTime.Gowdy

