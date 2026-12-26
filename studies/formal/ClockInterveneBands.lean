import Formal.ClockInterveneArchive

/-! Three energies of the ready packet. Keep the physical Hamiltonian
and both independent buttons. An arbitrary starting phase is allowed. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

abbrev Level := Fin 3

def part (n : Level) : Labels := fun a b =>
  if n = 0 then 1/4 else if n = 1 then (sign a + sign b)/4 else (sign a * sign b)/4

def band (i j : Bool) (n : Level) := trial i j (part n)

theorem part_energy (n : Level) (a b : Bool) :
    smallH (part n) a b = (n.val : ℂ) * part n a b := by
  fin_cases n <;> cases a <;> cases b <;> norm_num [smallH,part,sign]

theorem eigen_band (i j : Bool) (n : Level) :
    device (band i j n) = (n.val : ℂ) • band i j n := by
  have h : device (encode (part n)) = (n.val : ℂ) • encode (part n) := by
    rw [encoded_law]
    funext x
    simp only [encode,part_energy,Pi.smul_apply,smul_eq_mul]
    ring
  rw [band,trial,drive_commutes,h,← buttons_act,← buttons_act,map_smul]

theorem part_mass (i j : Bool) (n : Level) :
    StillGround.mass (band i j n) = if n = 1 then 1/2 else 1/4 := by
  rw [band,trial,drive_norm,encoded_norm]
  fin_cases n <;> norm_num [part,size,sign,map_div₀,map_ofNat,normSq_ofNat]

theorem bands_normal (i j : Bool) : (∑ n, StillGround.mass (band i j n)) = 1 := by
  simp_rw [part_mass]
  norm_num [Fin.sum_univ_succ,show (2 : Level) ≠ 1 by decide]

/-- The state for a relative phase z, later specialized to exp(-it). -/
def hand (z : ℂ) (a : Bool) := (1 + sign a * z)/2
def running (z : ℂ) : Labels := fun a b => hand z a * hand z b

theorem start : running 1 = ready := by
  funext a b
  cases a <;> cases b <;> norm_num [running,hand,sign,ready]

theorem hands_sum (z : ℂ) (hz : normSq z = 1) :
    normSq (hand z false) = (1 + z.re)/2 ∧ normSq (hand z true) = (1 - z.re)/2 := by
  have p : hand z false = (1+z)/2 := by simp [hand,sign]
  have q : hand z true = (1-z)/2 := by simp [hand,sign,sub_eq_add_neg]
  rw [p,q,map_div₀,map_div₀,normSq_add,normSq_sub,hz,half_div]
  simp
  constructor <;> ring

theorem phase_size (z : ℂ) (hz : normSq z = 1) : size (running z) = 1 := by
  simp [size,running,(hands_sum z hz).1,(hands_sum z hz).2]
  ring

theorem phase_contrast (z : ℂ) (hz : normSq z = 1) : contrast (running z) = z.re := by
  rw [contrast,running,running,map_mul,map_mul,(hands_sum z hz).1,(hands_sum z hz).2]
  ring

theorem synthesis (i j : Bool) (z : ℂ) (x : Bits) :
    trial i j (running z) x = band i j 0 x + z * band i j 1 x + z^2 * band i j 2 x := by
  simp only [band,trial,drive_labels,encode,push,running,hand]
  norm_num [part,show (2 : Level) ≠ 1 by decide,show (2 : Level) ≠ 0 by decide]
  ring

theorem phase_sum (i j : Bool) (z : ℂ) (x : Bits) :
    (∑ n : Level, z^n.val * band i j n x) = trial i j (running z) x := by
  rw [synthesis]
  norm_num [Fin.sum_univ_succ]
  ring

theorem phase_rate (i j : Bool) {z : ℂ} (hz : normSq z = 1) :
    (born (dm (trial i j (running z))) (accept i j)).re = (1 + z.re)/2 := by
  rw [physical_rate _ _ _ (phase_size _ hz),phase_contrast _ hz]

end ClockNetwork.Intervene.Relay
