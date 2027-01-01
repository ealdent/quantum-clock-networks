import TorusBoundaryGap

/-! # At least one half turn moves the action by a definite amount -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

variable {i j k : Site} {σ r t : ℝ}

theorem corner {F : ℝ → ℝ → ℝ → ℝ} {M : ℝ} (h : 8*M < σ * cube F) :
    ∃ x y z : ℝ, x^2 = 1 ∧ y^2 = 1 ∧ z^2 = 1 ∧ M < |σ| * |F x y z| := by
  by_contra! bad
  have hx (x y z : ℝ) (h₁ : x^2 = 1) (h₂ : y^2 = 1) (h₃ : z^2 = 1) :
      -M ≤ σ * F x y z ∧ σ * F x y z ≤ M :=
    abs_le.mp ((abs_mul _ _).trans_le (bad x y z h₁ h₂ h₃))
  have hp : (1:ℝ)^2 = 1 := one_pow _
  have hn : (-1:ℝ)^2 = 1 := by norm_num
  simp only [cube,square] at h
  linarith only [h,(hx 1 1 1 hp hp hp).2,(hx (-1) 1 1 hn hp hp).1,(hx 1 (-1) 1 hp hn hp).1,
    (hx (-1) (-1) 1 hn hn hp).2,(hx 1 1 (-1) hp hp hn).1,(hx (-1) 1 (-1) hn hp hn).2,
    (hx 1 (-1) (-1) hp hn hn).2,(hx (-1) (-1) (-1) hn hn hn).1]

theorem change_sum (G H : ℝ → ℝ → ℝ → ℝ) :
    cube (fun x y z => G x y z - H x y (-z)) = cube G + cube H := by
  simp only [cube,square,neg_neg]
  ring

theorem variation (hs : Signed u a i j k σ) :
    ∃ C > 0, ∀ r ∈ Icc (s-a) (s+a), ∀ t ∈ Icc (s-a) (s+a), r < t →
      ∃ U V : Site → ℝ, (∀ l, (U l)^2 = 1) ∧ (∀ l, (V l)^2 = 1) ∧
        C * (t-r) ≤ |action hs.window r t k U V Real.pi - action hs.window r t k U V 0| := by
  obtain ⟨m,hm,hl⟩ := gap_min hs
  have hn : σ ≠ 0 := by
    have h := (hm.trans_le (hl s (middle s hs.window.pos)))
    unfold gap at h
    exact left_ne_zero_of_mul (ne_of_gt h)
  refine ⟨(m/8)/|σ|,by positivity,?_⟩
  intro r hr t ht h
  let G := integrated u hs.window.pos r t i j k
  let F := fun x y z => G 1 x y z - G (-1) x y (-z)
  have hpos : 8 * ((m/8)*(t-r)) < σ * cube F := by
    have hp : (t-r) * m ≤ σ * cube (G 1) := gap_integral hs hr ht h.le hl
    have hq : 0 < σ * cube (G (-1)) := endpoint_signed hs h (inside hr ht) (by simp)
    rw [show cube F = cube (G 1) + cube (G (-1)) from change_sum _ _,mul_add]
    linarith only [hp,hq]
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := corner hpos
  refine ⟨oneAt k z,threeAt i j k x y 1,one_unit _ hz,three_unit _ _ _ hx hy,?_⟩
  rw [start_energy,end_energy hs.window hs.ik hs.jk,abs_sub_comm,div_mul_eq_mul_div]
  exact (div_le_iff₀' (abs_pos.mpr hn)).mpr he.le

#print axioms corner
#print axioms variation

end ADM.Quantum.TorusAtlas.Clip.Boundary
