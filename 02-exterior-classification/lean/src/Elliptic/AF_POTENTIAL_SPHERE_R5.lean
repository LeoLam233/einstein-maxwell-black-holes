import TOD2_NORM_RADIAL_KILLING_BOUND_R2
import MODEL_FOUNDATION_R3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! C30R L2759–2767: the real end coordinate derivative estimate gives
uniform angular comparison by three actual paths with radii ≥ r/2.
The compact-path price is derived with the same field derivative. -/
namespace EMClassification.Tod4
open Filter Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section

def farAcuteChord (r : ℝ) (a b : SpaceModel) (t : ℝ) : SpaceModel :=
  r • ((1-t) • a + t • b)

theorem farAcuteChord_ge_half_radius
    (r : ℝ) (hr : 0 ≤ r) (a b : SpaceModel) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hAB : 0 ≤ inner ℝ a b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    r/2 ≤ ‖farAcuteChord r a b t‖ := by
  let v : SpaceModel := (1-t) • a + t • b
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hh : ‖v‖^2 =
      (1-t)^2+t^2+2*(1-t)*t*inner ℝ a b := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm b a, norm_smul, norm_smul,ha,hb, Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht0,abs_of_nonneg ht1]
    ring
  have hp : 0 ≤ 2*(1-t)*t*inner ℝ a b :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht1) ht0) hAB
  have hs : (1 / 2 : ℝ) ≤ ‖v‖ := by
    nlinarith only [hh,hp,sq_nonneg (2*t-1),norm_nonneg v]
  change r / 2 ≤ ‖r • v‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  convert mul_le_mul_of_nonneg_left hs hr using 1; ring

theorem farAcuteChord_deriv (r : ℝ) (a b : SpaceModel) (t : ℝ) :
    HasDerivAt (farAcuteChord r a b) (r • (b-a)) t := by
  have h₁ : HasDerivAt (fun s : ℝ => (1-s) • a) (-a) t := by
    have h := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).smul_const a
    rw [zero_sub,neg_smul,one_smul] at h
    exact h
  have h₂ : HasDerivAt (fun s : ℝ => s • b) b t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const b
  have h := (h₁.add h₂).const_smul r
  have he : r • (-a+b) = r • (b-a) := by rw [sub_eq_add_neg,add_comm]
  rw [he] at h
  exact h

theorem originalFarPotential_chord_estimate
    (u : SpaceModel → ℝ) (Du : SpaceModel → SpaceModel →L[ℝ] ℝ)
    (R δ C r : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hC : 0 ≤ C) (hr : 2*R < r)
    (hDu : ContinuousOn Du {x : SpaceModel | R < ‖x‖})
    (hd : ∀ x : SpaceModel, R < ‖x‖ → HasFDerivAt u (Du x) x)
    (hPrice : ∀ x : SpaceModel, R < ‖x‖ → ‖Du x‖ ≤ C*‖x‖^(-1-δ : ℝ))
    (a b : SpaceModel) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hAB : 0 ≤ inner ℝ a b) :
    ‖u (r • b) - u (r • a)‖ ≤ 2*C*r*(r/2)^(-1-δ : ℝ) := by
  have hr0 : 0 < r := lt_of_le_of_lt (mul_nonneg (by norm_num) hR) hr
  let X := farAcuteChord r a b
  let W := r • (b-a)
  let f := u ∘ X
  let df := fun t => Du (X t) W
  let P : ℝ := 2*C*r*(r/2)^(-1-δ : ℝ)
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : R < ‖X t‖ :=
    (show R < r/2 by linarith only [hr]).trans_le (farAcuteChord_ge_half_radius r hr0.le a b ha hb hAB t ht)
  have hX : Continuous X := by
    unfold X farAcuteChord
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const) |>.const_smul r
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (df t) t :=
    (hd (X t) (hx t ht)).comp_hasDerivAt t (farAcuteChord_deriv r a b t)
  have hdf : ContinuousOn df (Icc (0:ℝ) 1) :=
    (hDu.comp hX.continuousOn hx).clm_apply continuousOn_const
  have hW : ‖W‖ ≤ 2*r := by
    change ‖r • (b-a)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr0]
    have h := norm_sub_le b a
    rw [ha,hb] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hr0.le]
  have hB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖df t‖ ≤ P := by
    have h := hPrice (X t) (hx t ht)
    have h' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (show 0<r/2 by positivity)
      (farAcuteChord_ge_half_radius r hr0.le a b ha hb hAB t ht)
      (show -1-δ ≤ 0 by linarith only [hδ])) hC
    calc
      _ ≤ ‖Du (X t)‖ * ‖W‖ := (Du (X t)).le_opNorm _
      _ ≤ (C*(r/2)^(-1-δ : ℝ))*(2*r) :=
        mul_le_mul (h.trans h') hW (norm_nonneg _) (by positivity)
      _ = _ := by unfold P; ring
  have h := norm_original_radial_fundamental_bound f df (fun _ => P) (show (0:ℝ) ≤ 1 by norm_num)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) hdf
      continuousOn_const (fun t ht => hf t ⟨ht.1.le,ht.2.le⟩) hB
  simpa [f,X,farAcuteChord,intervalIntegral.integral_const,smul_eq_mul] using h

theorem farPotential_fixed_axis_angular_estimate
    (u : SpaceModel → ℝ) (Du : SpaceModel → SpaceModel →L[ℝ] ℝ)
    (R δ C r : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hC : 0 ≤ C) (hr : 2*R < r)
    (hDu : ContinuousOn Du {x : SpaceModel | R < ‖x‖})
    (hd : ∀ x : SpaceModel, R < ‖x‖ → HasFDerivAt u (Du x) x)
    (hPrice : ∀ x : SpaceModel, R < ‖x‖ → ‖Du x‖ ≤ C*‖x‖^(-1-δ : ℝ))
    (a e v : SpaceModel) (ha : ‖a‖ = 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (hev : inner ℝ e v = 0) :
    ‖u (r • a) - u (r • e)‖ ≤ 6*C*r*(r/2)^(-1-δ : ℝ) := by
  let A : ℝ := 2*C*r*(r/2)^(-1-δ : ℝ)
  have hr0 : 0 < r := lt_of_le_of_lt (mul_nonneg (by norm_num) hR) hr
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have path (a b : SpaceModel) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : 0 ≤ inner ℝ a b) :
      ‖u (r • b) - u (r • a)‖ ≤ A :=
    originalFarPotential_chord_estimate u Du R δ C r hR hδ hC hr hDu hd hPrice a b ha hb h
  by_cases h : 0 ≤ inner ℝ a e
  · have q := path a e ha he h
    rw [norm_sub_rev] at q
    have h3 : 3*A = 6*C*r*(r/2)^(-1-δ : ℝ) := by unfold A; ring
    rw [← h3]
    linarith only [q,hA]
  · have hne : ‖-e‖ = 1 := by simpa only [norm_neg] using he
    have hAE : 0 ≤ inner ℝ a (-e) := by rw [inner_neg_right]; linarith only [lt_of_not_ge h]
    have hEV : 0 ≤ inner ℝ (-e) v := by rw [inner_neg_left,hev,neg_zero]
    have hVE : 0 ≤ inner ℝ v e := by
      have heV : inner ℝ v e = inner ℝ e v := real_inner_comm e v
      rw [heV,hev]
    have qa := path a (-e) ha hne hAE
    have qb := path (-e) v hne hv hEV
    have qc := path v e hv he hVE
    let d₁ : ℝ := u (r • e)-u (r • v)
    let d₂ : ℝ := u (r • v)-u (r • (-e))
    let d₃ : ℝ := u (r • (-e))-u (r • a)
    have hd : u (r • e) - u (r • a) = d₁+d₂+d₃ := by
      unfold d₁ d₂ d₃
      ring
    have hstep :
        ‖u (r • e) - u (r • a)‖ ≤ ‖d₁‖ + ‖d₂‖ + ‖d₃‖ := by
      rw [hd]
      linarith only [norm_add_le (d₁+d₂) d₃,norm_add_le d₁ d₂]
    change ‖d₃‖ ≤ A at qa
    change ‖d₂‖ ≤ A at qb
    change ‖d₁‖ ≤ A at qc
    rw [norm_sub_rev]
    calc
      _ ≤ _ := hstep
      _ ≤ 3*A := by linarith only [qa,qb,qc]
      _ = _ := by unfold A; ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.farAcuteChord_ge_half_radius
#print axioms EMClassification.Tod4.originalFarPotential_chord_estimate
#print axioms EMClassification.Tod4.farPotential_fixed_axis_angular_estimate