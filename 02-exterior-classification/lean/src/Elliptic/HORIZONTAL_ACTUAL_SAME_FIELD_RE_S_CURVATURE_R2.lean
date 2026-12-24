import TOD4_HORIZONTAL_ACTUAL_REGISTERED_REPACK_R3

/-! Same-field culmination of C30R (curvfield) before the
orthonormal conversion: the actual Re(F'_2 + (p-i j)F'_1) on the
real lifted coordinate pair is −m Ω. The few germ reads tie the
actual primitive/shift to the actual registered fields. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.StationaryRicci Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

theorem horizontalRepackedOne_differentiable
    (B : SpaceTimeModel→Ix4→ℝ) (x : HorizontalProduct)
    (hB : ∀ i,DifferentiableAt ℝ (fun y=>B y i) (horizontalPack x)) :
    DifferentiableAt ℝ (horizontalRepackedOne B) x := by
  have H := (actualWrittenOneLinear_differentientiable B (horizontalPack x) hB).comp x
    horizontalPack.toContinuousLinearMap.differentiableAt
  exact H.clm_comp (differentiableAt_const horizontalPack.toContinuousLinearMap)

theorem actualSectionExteriorAt_constant_smul
    (B : SectionCovector HorizontalProduct) (x u v : HorizontalProduct)
    (a : ℝ) (hB : DifferentiableAt ℝ B x) :
    sectionExteriorAt (fun y=>a • B y) x u v=a*sectionExteriorAt B x u v := by
  have h := (hB.hasFDerivAt.const_smul a).fderiv
  change fderiv ℝ (fun y=>a • B y) x = a • fderiv ℝ B x at h
  unfold sectionExteriorAt
  rw [h]
  simp only [sub_apply,ContinuousLinearMap.flip_apply,smul_apply,smul_eq_mul]
  ring

theorem actualHorizontalPhysical_registered_curvature_on_same_lift
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : HorizontalProduct) (i j : Ix3)
    (f D : SpaceModel→ℝ) (ξ wι : SectionCovector SpaceModel)
    (hχ : chiAngle (U (horizontalPack x)) t≠0) (ha : Real.sin t≠0)
    (h1 : Real.cos t≠1) (h2 : Real.cos t≠ -1)
    (hf : stationaryNorm (g (horizontalPack x)) stationTime =
      1-2*(U (horizontalPack x)).re+Complex.normSq (Φ (horizontalPack x)))
    (Kread : ∀ i j,(registeredMovedKilling g U Φ F H w t (horizontalPack x) i j).re =
      writtenZetaExterior (writtenStationaryY (registeredAngleMetric g U w t)) (horizontalPack x) i j)
    (hY : ∀ i,DifferentiableAt ℝ (fun y=>writtenStationaryY (registeredAngleMetric g U w t) y i)
      (horizontalPack x))
    (hDread : registeredAngleD U t (horizontalPack x)=D x.2)
    (hWread : horizontalRepackedOne (w t) x=horizontalRegisteredLocalW D wι x)
    (hYread : (fun z=>Real.sin t • horizontalRepackedOne
      (writtenStationaryY (registeredAngleMetric g U w t)) z) =ᶠ[𝓝 x]
        horizontalRegisteredYLower (Real.sin t) f D ξ wι)
    (hp : ∀ᶠ y in 𝓝 x,D y.2≠0 ∧ 1-registeredContactLambda t*f y.2≠0)
    (hDd : DifferentiableAt ℝ (D ∘ Prod.snd) x)
    (hWd : DifferentiableAt ℝ (horizontalRegisteredLocalW D wι) x)
    (hα : DifferentiableAt ℝ (horizontalRegisteredAlpha (Real.sin t) (registeredContactLambda t) f D ξ wι) x.2)
    (hm : DifferentiableAt ℝ (horizontalRegisteredMass (Real.cos t) (registeredContactLambda t) f D) x.2)
    (Θ : HorizontalProduct →L[ℝ] HorizontalProduct →L[ℝ] ℝ)
    (hΘread : ∀ a b,Θ a b=chartB (fun y=>complexReMatrix (registeredPrimitiveTheta U H (Real.cos t) y))
        (horizontalPack x) (horizontalPack a) (horizontalPack b))
    (hΘ : Θ=sectionExteriorAt (horizontalRegisteredLocalW D wι) x)
    (hDslot : Θ (1,0)=fderiv ℝ (D ∘ Prod.snd) x) :
    let α := horizontalRegisteredAlpha (Real.sin t) (registeredContactLambda t) f D ξ wι
    let u := horizontalProductLift (Real.sin t) (horizontalAlphaSlots α) i x
    let v := horizontalProductLift (Real.sin t) (horizontalAlphaSlots α) j x
    let S := fun y=>complexReMatrix (addForms (registeredAngleSecond U H w t y)
      (scaleForm (star (writtenAngleQFirst (U y) (Φ y) t)) (registeredAngleFirst U Φ F H w t y)))
    chartB S (horizontalPack x) (horizontalPack u) (horizontalPack v) =
      -horizontalRegisteredMass (Real.cos t) (registeredContactLambda t) f D x.2*
        spatialWrittenCurl (horizontalAlphaSlots α) x.2 i j := by
  let a := Real.sin t
  let ell := registeredContactLambda t
  let s := Real.cos t
  let α := horizontalRegisteredAlpha a ell f D ξ wι
  let u := horizontalProductLift a (horizontalAlphaSlots α) i x
  let v := horizontalProductLift a (horizontalAlphaSlots α) j x
  let S := fun y=>complexReMatrix (addForms (registeredAngleSecond U H w t y)
    (scaleForm (star (writtenAngleQFirst (U y) (Φ y) t)) (registeredAngleFirst U Φ F H w t y)))
  let Y := horizontalRepackedOne (writtenStationaryY (registeredAngleMetric g U w t))
  let W := horizontalRegisteredLocalW D wι
  let Yflat := horizontalRegisteredYLower a f D ξ wι
  have hS : 1+s≠0 := by intro h; exact h2 (by change 1+Real.cos t=0 at h; linarith)
  have hEll : ell≠0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) hS
  have hA : a^2=1-s^2 := by
    dsimp only [a,s]
    exact eq_sub_of_add_eq (Real.sin_sq_add_cos_sq t)
  have hY₀ : DifferentiableAt ℝ Y x := horizontalRepackedOne_differentiable _ _ hY
  have hY₁ : DifferentiableAt ℝ Yflat x := (hY₀.const_smul a).congr_of_eventuallyEq hYread.symm
  have hCurv := actualHorizontalRegistered_curvature_matches_field a ell s f D ξ wι x i j
    ha hEll hS hA rfl hp hDd hWd hY₁ hα hm Θ hΘ hDslot
  have hYext : sectionExteriorAt Yflat x u v=a*sectionExteriorAt Y x u v := by
    have hE := actualSectionExteriorAt_constant_smul Y x u v a hY₀
    exact (by
      unfold sectionExteriorAt
      rw [←hYread.fderiv_eq]
      exact hE)
  change chartB S (horizontalPack x) (horizontalPack u) (horizontalPack v)=_
  rw [horizontalPhysical_registered_real_repack g U Φ F H w t x hχ h1 h2 hf Kread hY u v]
  dsimp only
  rw [hDread,hWread,←hΘread]
  change (a/2)*sectionExteriorAt Y x u v +
    (a/(2*ell*D x.2))*Θ (u+(W x u/D x.2) • (1,0)) (v+(W x v/D x.2) • (1,0))=_
  change (1/2)*sectionExteriorAt Yflat x u v +
    (a/(2*ell*D x.2))*Θ (u+(W x u/D x.2) • (1,0)) (v+(W x v/D x.2) • (1,0))=_ at hCurv
  rw [hYext] at hCurv
  linarith only [hCurv]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalRepackedOne_differentiable
#print axioms EMClassification.Tod4.actualSectionExteriorAt_constant_smul
#print axioms EMClassification.Tod4.actualHorizontalPhysical_registered_curvature_on_same_lift