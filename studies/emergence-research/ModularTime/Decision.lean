import ModularTime.Padding
import ModularTime.Construction

/-! The decision problem optimizes the initial state and every positive
operator valued measurement. Each sector can have arbitrary phase
multiplicities. Its amplitudes are already sorted within phase blocks. -/
namespace ModularTime
open Real Finset
noncomputable section
variable {n : ℕ} {I : Type*} [Fintype I] [LinearOrder I]

theorem sector_optimum {z : Fin n → ℂ} (f : Frame z)
    (a : Fin n → I → ℝ) (ha : ∀ j i, 0 ≤ a j i) (ord : ∀ j, Antitone (a j)) :
    IsGreatest {x : ℝ | ∃ R E, Calibrated a z R ∧ Reader E ∧ score z R E = x} (aligned a) := by
  constructor
  · refine ⟨dress a (matchRank _ _), covariant z (matchRank _ _), valid f a feasible,
      covariant_reader f feasible, ?_⟩
    rw [born, rewind_covariant f, attain]
  · rintro _ ⟨R, E, h, y, rfl⟩
    obtain ⟨X,x,rfl⟩ := normalize_all f h
    exact (born z a X E).le.trans (upper a ha ord x (y.seed f))

structure Sector (n : ℕ) (d : ℝ) (I : Type*) [Fintype I] [LinearOrder I] where
  z : Fin n → ℂ
  a : Fin n → I → ℝ
  R : Block (Fin n) I
  E : Fin n → Block (Fin n) I
  frame : Frame z
  nonneg : ∀ j i, 0 ≤ a j i
  ordered : ∀ j, Antitone (a j)
  thermal : ∀ i, Thermal z d (fun j => a j i)
  mean : Calibrated a z R
  effects : Reader E

variable {d g : ℝ}

theorem Sector.bound (hn : 0 < n) (hd : 0 < d) (scale : (n:ℝ)*d*g = π)
    (S : Sector n d I) :
    score S.z S.R S.E ≤ limitGain n (exp (-g)) * weight S.a := by
  have hnd := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hn) hd
  have pg := pos_of_mul_pos_right (scale.symm ▸ pi_pos : 0 < (n:ℝ)*d*g) hnd.le
  obtain ⟨X,hX,eq⟩ := normalize_all S.frame S.mean
  have e := fun i => sorted_spacing S.frame hnd scale (fun j => S.nonneg j i) (S.thermal i)
  rw [← eq, born]
  exact ceiling hn (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr pg.le))
    S.a S.nonneg S.ordered (fun i => (e i).choose) (fun i => (e i).choose_spec)
    hX (S.effects.seed S.frame)

theorem Sector.equality (hn : 0 < n) (hd : 0 < d) (scale : (n:ℝ)*d*g = π)
    (S : Sector n d I)
    (attains : score S.z S.R S.E = limitGain n (exp (-g)) * weight S.a) :
    ∀ i, ∃ (e : Equiv.Perm (Fin n)) (c : ℝ), ∀ j, S.a (e j) i = c * teeth n (exp (-g)) j := by
  have hnd := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hn) hd
  have pg := pos_of_mul_pos_right (scale.symm ▸ pi_pos : 0 < (n:ℝ)*d*g) hnd.le
  obtain ⟨X,hX,eq⟩ := normalize_all S.frame S.mean
  have e := fun i => sorted_spacing S.frame hnd scale (fun j => S.nonneg j i) (S.thermal i)
  rw [← eq, born] at attains
  intro i
  exact ⟨(e i).choose, rigid hn (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr pg.le))
    S.a S.nonneg S.ordered (fun k => (e k).choose) (fun k => (e k).choose_spec)
    hX (S.effects.seed S.frame) attains i⟩

def model (hn : 0 < n) (scale : (n:ℝ)*d*g = π) : Sector n d Unit :=
  let z := fun i => tick d (canonical n g i ())
  have f : Frame z := regular_frame scale (amplitude_pos hn _)
  { z := z
    a := canonical n g
    R := dress (canonical n g) (matchRank _ _)
    E := covariant z (matchRank _ _)
    frame := f
    nonneg := fun _ _ => mul_nonneg (amplitude_pos hn _).le (pow_nonneg (exp_pos _).le _)
    ordered := fun _ _ _ _ => le_rfl
    thermal := fun _ _ _ => rfl
    mean := valid f _ feasible
    effects := covariant_reader f feasible }

theorem realized (hn : 0 < n) (scale : (n:ℝ)*d*g = π) :
    ∃ S : Sector n d Unit, weight S.a = 1 ∧
      (∀ t, (orbit S.z S.R t).trace = 1) ∧ score S.z S.R S.E = limitGain n (exp (-g)) := by
  let S := model hn scale
  have h : weight S.a = 1 := canonical_mass hn g
  have f := S.frame
  refine ⟨S,h,fun t => ?_,?_⟩
  · change (orbit S.z (dress S.a (matchRank _ _)) t).trace = _
    rw [trace_weight f S.a feasible, h, Complex.ofReal_one]
  · change score S.z (dress S.a (matchRank _ _)) (covariant S.z (matchRank _ _)) = _
    rw [born, rewind_covariant f]
    have u : gain S.a (matchRank _ _) (matchRank _ _) = limitGain n (exp (-g)) * weight S.a :=
      geometric_gain hn _ (fun _ => amplitude n (exp (-g)))
    rw [u,h,mul_one]

theorem sectors {C : Type*} [Fintype C] (hn : 0 < n) (hd : 0 < d)
    (scale : (n:ℝ)*d*g = π) (S : C → Sector n d I)
    (norm : ∑ c, weight (S c).a = 1) :
    (∑ c, score (S c).z (S c).R (S c).E) / n ≤ limitGain n (exp (-g)) / n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := sum_le_sum (s := univ) fun c _ => (S c).bound hn hd scale
  rwa [← mul_sum, norm, mul_one] at h

end
end ModularTime
