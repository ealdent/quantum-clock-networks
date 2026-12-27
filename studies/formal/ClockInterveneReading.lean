import Formal.ClockInterveneOneBound

/-! Measure the actual clock bit K on the unique ground ray. Both results
count. Feed the outcome to any subsequent instrument whose individual
Kraus paths preserve the Hamiltonian. No energy-bearing helper is supplied. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Finset Complex
open scoped ComplexConjugate

def flat : Labels := fun _ _ => 1/2
def ground := encode flat

theorem flat_size : size flat = 1 := by
  norm_num [size,flat,map_div₀,map_ofNat,normSq_ofNat]

theorem ground_energy : device ground = 0 := by
  rw [ground,encoded_law]
  funext x
  simp [encode,smallH,flat]

theorem ground_mass : StillGround.mass ground = 1 := by rw [ground,encoded_norm,flat_size]

theorem dial_energy {g : Vector} (h : device g = 0) {i : Site} (hi : FreeSite i) :
    device (dial i g) = dial i g := by
  rw [dial_H hi,h,ground_flip h]
  funext x
  simp [dial]

theorem dial_mass (i : Site) (g : Vector) :
    StillGround.mass (dial i g) = StillGround.mass g := by
  simp [StillGround.mass,dial,signs]

theorem scale_mass (z : ℂ) (g : Vector) :
    StillGround.mass (z • g) = normSq z * StillGround.mass g := by
  simp [StillGround.mass,Finset.mul_sum]

def branch (i : Site) (b : Bool) (g : Vector) : Vector := fun x =>
  if x i = b then g x else 0

theorem split_read (i : Site) (b : Bool) (g : Vector) :
    branch i b g = (1/2 : ℂ) • g + (sign b / 2) • dial i g := by
  funext x
  cases b <;> cases h : x i <;> simp [branch,h,sign,dial] <;> ring

theorem scaled_ground {g : Vector} (h : device g = 0) (c : ℂ) : device (c • g) = 0 := by
  funext x
  change device (fun y => c * g y) x = 0
  rw [scale_device,h]
  simp

theorem scaled_one {f : Vector} (h : device f = f) (c : ℂ) :
    device (c • f) = c • f := by
  funext x
  change device (fun y => c * f y) x = _
  rw [scale_device,h]
  rfl

theorem half_div : normSq (2 : ℂ) = 4 := by
  simpa using (Complex.normSq_ofReal (2:ℝ)).trans (by norm_num : (2:ℝ)*2 = 4)

/-- One sharp read injects equal weight into energies zero and one.
The two branches are retained at their original probabilities. -/
theorem read_weight {i : Site} (hi : FreeSite i) (b : Bool) :
    StillGround.mass (branch i b ground) = 1/2 := by
  rw [split_read,masses (scaled_ground ground_energy _)
    (scaled_one (dial_energy ground_energy hi) _),scale_mass,scale_mass,dial_mass,ground_mass,
    map_div₀,map_div₀,half_div,signs,map_one]
  norm_num

theorem one_read {J : Type} [Fintype J]
    (outcome : J → Bool) (Kraus : J → Vector →ₗ[ℂ] Vector)
    (conserves : ∀ k g, device (Kraus k g) = Kraus k (device g))
    (all_counted : ∑ k, StillGround.mass (Kraus k (branch K (outcome k) ground)) = 1)
    (i j : Bool) :
    (∑ k, (born (dm (Kraus k (branch K (outcome k) ground))) (accept i j)).re)
      ≤ oneCeiling := by
  simp_rw [split_read,map_add] at all_counted ⊢
  apply one_bound_sum _ _ _ _ all_counted
  · intro k
    rw [conserves, scaled_ground ground_energy,map_zero]
  · intro k
    rw [conserves,scaled_one (dial_energy ground_energy hands.1)]

theorem unread (g : Vector) (i : Site) (x y : Bits) :
    dm (branch i false g) x y + dm (branch i true g) x y =
    (dm g x y + dm (dial i g) x y)/2 := by
  cases a : x i <;> cases b : y i <;> simp [dm,branch,dial,a,b,sign]

theorem average_stationary {ρ σ : Kernel} (a : Stationary ρ) (b : Stationary σ) :
    Stationary (fun x y => (ρ x y + σ x y)/2) := by
  intro x y
  have e (f g : Vector) (t : Bits) :
      device (fun r => (f r + g r)/2) t = (device f t + device g t)/2 := by
    simp_rw [add_div,div_eq_mul_inv,mul_comm _ (2:ℂ)⁻¹]
    exact linear_H _ _ _ _ _
  change device (fun z => (ρ z y + σ z y)/2) x - device (fun z => (ρ x z + σ x z)/2) y = 0
  rw [e (fun z => ρ z y) (fun z => σ z y),e (ρ x) (σ x)]
  have h : device (fun z => ρ z y) x = device (ρ x) y := sub_eq_zero.mp (a x y)
  have t : device (fun z => σ z y) x = device (σ x) y := sub_eq_zero.mp (b x y)
  rw [h,t,sub_self]

/-- Measuring and ignoring the clock always leaves a stationary input
here. Conditional control and an unread measurement differ. -/
theorem discarded_read :
    Stationary (dm (branch K false ground) + dm (branch K true ground)) := by
  have a : Stationary (dm ground) := eigen_stationary (E := 0) (by simp [ground_energy])
  have b : Stationary (dm (dial K ground)) :=
    eigen_stationary (E := 1) (by simp [dial_energy ground_energy hands.1])
  simp only [show dm (branch K false ground) + dm (branch K true ground) =
    (fun x y => (dm ground x y + dm (dial K ground) x y)/2) from
      funext fun x => funext fun y => unread ground K x y]
  exact average_stationary a b

end ClockNetwork.Intervene.Relay
