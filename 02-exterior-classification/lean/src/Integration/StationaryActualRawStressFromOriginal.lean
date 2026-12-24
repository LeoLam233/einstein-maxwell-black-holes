import integration_tod3.StationaryActualRotationPointGeometry
import integration_tod3.StationaryActualNormalizedAngleChart
import integration_tod3.StationaryActualRawStressAngle

/-! Actual physical stress derivative at a regular angle, from
the original real Lorentz frame and Hodge pair. The needed
Hermitian symmetries are derived for the same Dg and same
two reference forms, before pulling them through the true A. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci Tod4
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actual_conformal_preserves_writtenSelfDual
    (D : SpaceTimeModel→ℝ) (g : Cov2) (P : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (d₀ : D x≠0) (g₀ : IsUnit (g x).det) (h : IsWrittenSelfDual g P x) :
    IsWrittenSelfDual (conformalMetric D g) P x := by
  unfold IsWrittenSelfDual
  rw [actual_Hodge_conformal D g (readRealTwo P) x d₀ g₀,
    actual_Hodge_conformal D g (readImagTwo P) x d₀ g₀]
  exact h

theorem actual_registered_raw_stress_angle
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel) (J : R4)
    (hJ : IsUnit J.det) (hMet : g x=J.transpose*ηLorentzFour*J)
    (hG : (g x).det<0)
    (hf : stationaryNorm (g x) stationTime=1-2*(U x).re+Complex.normSq (Φ x))
    (hχ : chiAngle (U x) t≠0)
    (wT : ∀ᶠ θ in 𝓝 t,w θ x 0=1-registeredAngleD U θ x)
    (wDiff : ∀ i,DifferentiableAt ℝ (fun θ=>w θ x i) t)
    (hFs : skew (F x)) (hHs : skew (H x))
    (hFd : IsWrittenSelfDual g F x) (hHd : IsWrittenSelfDual g H x) :
    let p := registeredAngleMetric g U w
    let P := fun θ=>registeredAngleFirst U Φ F H w θ x
    let Q := fun θ=>registeredAngleSecond U H w θ x
    let K := rankUnscaledField (fun _=>stationTime) (w t) (registeredAngleD U t)
      (fun y=>writtenAngleKillingCombo (U y) (Φ y) (stationaryNorm (g y) stationTime) (F y) (H y) t) x
    let ζ := actualAngleZetaField (registeredAngleD U) w t
    let M := rankTerm stationTime (ζ x)
    let S : ℝ→R4 := fun θ=>actualTwoFieldSource (p θ x)⁻¹ (P θ) (Q θ)
    MatrixAngleDeriv S (M.transpose*S t+S t*M-sourcePairMatrix (p t x)⁻¹ K (Q t)) t := by
  let D := registeredAngleD U
  let A := fun θ=>actualRankA stationTime (w θ x) (D θ x)
  let p := registeredAngleMetric g U w
  let r := fun θ=>D θ x • g x
  let C (θ : ℝ) := conformalMetric (D θ) g
  let χ := fun y=>chiAngle (U y) t
  let f := stationaryNorm (g x) stationTime
  let M := rankTerm stationTime (actualAngleZetaField D w t x)
  let K := writtenAngleKillingCombo (U x) (Φ x) f (F x) (H x) t
  let P := fun θ y=>scaleForm (star (chiAngle (U y) θ)) (writtenAngleZFirst (U y) (Φ y) (F y) (H y) θ)
  let Q := fun θ y=>scaleForm (star (chiAngle (U y) θ)) (writtenAngleZSecond (U y) (H y) θ)
  let X₁ := fun y=>scaleForm (writtenAngleQFirst (U y) (Φ y) t) (scaleForm (star (χ y)/χ y) (H y))
  let X₂ := fun y=>scaleForm (writtenAngleQSecond (U y) t) (scaleForm (star (χ y)/χ y) (H y))
  have d0 : 0<D t x := Complex.normSq_pos.mpr hχ
  have hInv : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hG.ne
  have dD := actual_normSq_angle_Deriv (chiAngle (U x)) (-sinAngle t*(1-U x)) t
    (actual_chiAngle_derivative (U x) t)
  have dDread : angleScalarDot D t x=trueNormSqAngleDerivative (χ x) (-sinAngle t*(1-U x)) := dD.deriv
  have derivD : HasDerivAt (fun θ=>D θ x) (angleScalarDot D t x) t := by rw [dDread]; exact dD
  have N (θ : ℝ) (n : w θ x 0=1-D θ x) : (∑ i,stationTime i*w θ x i)=1-D θ x := by
    simpa [stationTime,ite_mul] using n
  have ev0 : ∀ᶠ θ in 𝓝 t,0<D θ x := derivD.continuousAt.eventually (isOpen_Ioi.mem_nhds d0)
  have hA : MatrixAngleDeriv A (A t*M) t := by
    intro i j
    have dd := actual_rank_angleDiff stationTime (fun θ=>D θ x) (fun θ=>w θ x) t
      (angleScalarDot D t x) (angleOneFormDot w t x) d0.ne' derivD (fun i=>(wDiff i).hasDerivAt) i j
    rw [actual_rank_generator stationTime (w t x) (angleOneFormDot w t x)
      (D t x) (angleScalarDot D t x) d0.ne' (N t wT.self_of_nhds)] at dd
    exact dd
  have grp : ∀ᶠ θ in 𝓝 t, IsUnit (r θ).det ∧ IsUnit (p θ x).det ∧ IsUnit (A θ).det ∧
      p θ x=(A θ).transpose*r θ*A θ := by
    filter_upwards [ev0,wT] with θ ht hn
    have detA := actual_rank_det stationTime (w θ x) (D θ x) ht.ne' (N θ hn)
    have detP := actual_rank_metric_det (g x) stationTime (w θ x) (D θ x) ht.ne' (N θ hn)
    refine ⟨?_,?_,isUnit_iff_ne_zero.mpr (detA ▸ one_div_ne_zero ht.ne'),?_⟩
    · unfold r
      rw [Matrix.det_smul]
      exact ((isUnit_iff_ne_zero.mpr ht.ne').pow _).mul hInv
    · change IsUnit (actualRankMetric (g x) stationTime (w θ x) (D θ x)).det
      rw [detP]
      exact ((isUnit_iff_ne_zero.mpr ht.ne').pow 2).mul hInv
    · change D θ x • ((A θ).transpose*g x*A θ)=(A θ).transpose*(D θ x • g x)*A θ
      rw [mul_smul_comm,smul_mul_assoc]
  let Z₁ := fun y=>writtenAngleZFirst (U y) (Φ y) (F y) (H y) t
  let Z₂ := fun y=>writtenAngleZSecond (U y) (H y) t
  have z₁shape : Z₁=(fun y=>subtractComplexField (F y) (H y)
      (Φ y*((cosAngle t-1)/(2*χ y)))) := by
    funext y i j
    unfold Z₁ writtenAngleZFirst subtractComplexField gAngle rotatedG χ chiAngle
    ring
  have z₂shape : Z₂=(fun y=>scaleForm (secondZ (U y) (cosAngle t) (sinAngle t) 1) (H y)) := by
    funext y i j
    unfold Z₂ writtenAngleZSecond scaleForm secondZ rotatedG
    ring
  have zd₁ : IsWrittenSelfDual g Z₁ x := by
    rw [z₁shape]
    exact actual_writtenSelfDual_subtract_field g F H _ x hFd hHd
  have zd₂ : IsWrittenSelfDual g Z₂ x := by
    rw [z₂shape]
    exact actual_writtenSelfDual_complex_scale g H _ x hHd
  have zs₁ : skew (Z₁ x) := by
    rw [z₁shape]
    intro i j
    unfold subtractComplexField
    dsimp only
    rw [hFs i j,hHs i j]
    ring
  have zs₂ : skew (Z₂ x) := by
    rw [z₂shape]
    exact actual_complexScale_alternating _ _ hHs
  have refP : IsWrittenSelfDual (C t) (P t) x :=
    actual_conformal_preserves_writtenSelfDual (D t) g _ x d0.ne' hInv
      (actual_writtenSelfDual_complex_scale g Z₁ _ x zd₁)
  have refQ : IsWrittenSelfDual (C t) (Q t) x :=
    actual_conformal_preserves_writtenSelfDual (D t) g _ x d0.ne' hInv
      (actual_writtenSelfDual_complex_scale g Z₂ _ x zd₂)
  have xD (q : SpaceTimeModel→ℂ) :
      IsWrittenSelfDual (C t) (fun y=>scaleForm (q y) (scaleForm (star (χ y)/χ y) (H y))) x :=
    actual_conformal_preserves_writtenSelfDual (D t) g _ x d0.ne' hInv
      (actual_writtenSelfDual_complex_scale g _ q x
        (actual_writtenSelfDual_complex_scale g H _ x hHd))
  let refJ := Real.sqrt (D t x) • J
  have frame := actual_conformal_Lorentz_frame (g x) J (D t x) hJ hMet d0
  have hRJ : IsUnit refJ.det := frame.1
  have hRM : C t x=refJ.transpose*ηLorentzFour*refJ := frame.2
  have confInv : IsUnit (C t x).det := grp.self_of_nhds.1
  have hSym (X Z : SpaceTimeModel→Two) (xs : skew (X x)) (zs : skew (Z x))
      (xd : IsWrittenSelfDual (C t) X x) (zd : IsWrittenSelfDual (C t) Z x) (i j : Ix) :
      sourcePair ((r t)⁻¹ : R4) (X x) (Z x) i j=sourcePair ((r t)⁻¹ : R4) (Z x) (X x) i j :=
    actual_signed_dual_source_pair_symmetry (C t x) refJ 1 (Or.inl rfl) hRJ confInv hRM
      (X x) (Z x) xs zs
      (actual_writtenHodge_as_physicalPoint (C t) X x xd.1)
      (actual_writtenHodge_as_physicalPoint (C t) Z x zd.1) i j
  have hR : MatrixAngleDeriv (fun θ=>actualTwoFieldSource (r θ)⁻¹ (P θ x) (Q θ x))
      (-(sourcePairMatrix (r t)⁻¹ K (Q t x))) t := by
    intro i j
    rw [show (fun θ=>actualTwoFieldSource (r θ)⁻¹ (P θ x) (Q θ x) i j)=
      (fun θ=>sourcePair ((r θ)⁻¹ : R4) (P θ x) (P θ x) i j+sourcePair ((r θ)⁻¹ : R4) (Q θ x) (Q θ x) i j)
      from funext (fun θ=>actualTwoFieldSource_reads _ _ _ _ _),Matrix.neg_apply,actual_sourcePairMatrix_read]
    exact actual_manuscript_reference_stress_angle (U x) (Φ x) (F x) (H x) f t
      (fun θ=>((r θ)⁻¹ : R4)) i j hf hχ
      (fun a b=>actualInverseConformal_angle (g x) (fun θ=>D θ x) _ t hInv d0.ne' dD a b)
      (hSym X₁ (P t) (actual_complexScale_alternating _ _ (actual_complexScale_alternating _ _ hHs))
        (actual_complexScale_alternating _ _ zs₁) (xD _) refP i j)
      (hSym X₂ (Q t) (actual_complexScale_alternating _ _ (actual_complexScale_alternating _ _ hHs))
        (actual_complexScale_alternating _ _ zs₂) (xD _) refQ i j)
  have result := actual_raw_two_field_source_derivative A r (fun θ=>p θ x) (fun θ=>P θ x) (fun θ=>Q θ x)
    K t M hA grp hR
  have comm (z : ℂ) (B : Two) (θ : ℝ) :
      pullActualTwo (fun a i=>(A θ a i:ℂ)) (scaleForm z B)=
        scaleForm z (pullActualTwo (fun a i=>(A θ a i:ℂ)) B) := by
    funext i j
    unfold pullActualTwo scaleForm
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  simpa only [P,Q,comm,registeredAngleFirst,registeredAngleSecond,rankScaledField,rankUnscaledField]
    using result

#print axioms actual_registered_raw_stress_angle
end
end EMClassification.Tod3.StationaryTransform

