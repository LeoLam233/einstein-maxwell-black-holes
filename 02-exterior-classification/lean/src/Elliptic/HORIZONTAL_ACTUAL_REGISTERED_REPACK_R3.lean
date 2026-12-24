import TOD4_HORIZONTAL_ACTUAL_RANK_VECTORS_R2
import TOD4_HORIZONTAL_REGISTERED_CURVATURE_GEOMETRY_R3

/-! The genuine §5 combined physical two-form, not a separate
model one-form, in the actual product chart of §6. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.StationaryRicci Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

abbrev horizontalPack : HorizontalProduct ≃L[ℝ] SpaceTimeModel := actualAxisRepack.symm

def horizontalRepackedOne (A : SpaceTimeModel→Ix4→ℝ) : SectionCovector HorizontalProduct :=
  fun y => (actualWrittenOneLinear (A (horizontalPack y))).comp horizontalPack.toContinuousLinearMap

theorem horizontalPack_time : horizontalPack (1,0)=eAxis 0 := by
  apply actualAxisRepack.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,actual_axisRepack_axis0]

theorem horizontalRepackedOne_write_ext
    (A : SpaceTimeModel→Ix4→ℝ) (x u v : HorizontalProduct)
    (hA : ∀ i,DifferentiableAt ℝ (fun y=>A y i) (horizontalPack x)) :
    sectionExteriorAt (horizontalRepackedOne A) x u v =
      chartB (writtenZetaExterior A) (horizontalPack x) (horizontalPack u) (horizontalPack v) := by
  let L := horizontalPack.toContinuousLinearMap
  let P := fun y=>actualWrittenOneLinear (A y)
  have hp : ContDiffAt ℝ 2 L x := L.contDiff.contDiffAt
  have hw : DifferentiableAt ℝ P (L x) :=
    actualWrittenOneLinear_differentientiable A _ hA
  have hRead : sectionPullOne L P=horizontalRepackedOne A := by
    funext y
    rw [sectionPullOne,L.hasFDerivAt.fderiv]
    rfl
  have h := sectionExteriorOne_pull L P x u v hp hw
  rw [hRead,L.hasFDerivAt.fderiv] at h
  exact h.trans (sectionExteriorAt_is_same_writtenZeta A (L x) (L u) (L v) hA)

theorem horizontalPhysical_registered_real_repack
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : HorizontalProduct)
    (hχ : chiAngle (U (horizontalPack x)) t≠0)
    (h1 : Real.cos t≠1) (h2 : Real.cos t≠ -1)
    (hf : stationaryNorm (g (horizontalPack x)) stationTime =
        1-2*(U (horizontalPack x)).re+Complex.normSq (Φ (horizontalPack x)))
    (Kread : ∀ i j,(registeredMovedKilling g U Φ F H w t (horizontalPack x) i j).re =
      writtenZetaExterior (writtenStationaryY (registeredAngleMetric g U w t)) (horizontalPack x) i j)
    (hY : ∀ i,DifferentiableAt ℝ (fun y=>writtenStationaryY (registeredAngleMetric g U w t) y i)
      (horizontalPack x))
    (u v : HorizontalProduct) :
    let D := registeredAngleD U t (horizontalPack x)
    let W := horizontalRepackedOne (w t) x
    let Y := horizontalRepackedOne (writtenStationaryY (registeredAngleMetric g U w t))
    let Θ := fun u v : HorizontalProduct=>chartB (fun y=>complexReMatrix
      (registeredPrimitiveTheta U H (Real.cos t) y)) (horizontalPack x) (horizontalPack u) (horizontalPack v)
    let S := fun y=>complexReMatrix (addForms (registeredAngleSecond U H w t y)
      (scaleForm (star (writtenAngleQFirst (U y) (Φ y) t)) (registeredAngleFirst U Φ F H w t y)))
    chartB S (horizontalPack x) (horizontalPack u) (horizontalPack v) =
      (Real.sin t/2)*sectionExteriorAt Y x u v +
        (Real.sin t/(2*registeredContactLambda t*D))*
          Θ (u+(W u/D) • (1,0)) (v+(W v/D) • (1,0)) := by
  let q := horizontalPack x
  let D := registeredAngleD U t q
  let Θ₀ := registeredPrimitiveTheta U H (Real.cos t)
  let G := registeredAngleMetric g U w t
  let W := horizontalRepackedOne (w t) x
  let S := fun y=>complexReMatrix (addForms (registeredAngleSecond U H w t y)
    (scaleForm (star (writtenAngleQFirst (U y) (Φ y) t)) (registeredAngleFirst U Φ F H w t y)))
  let K := writtenZetaExterior (writtenStationaryY G)
  let A := fun y=>complexReMatrix (rankUnscaledField (fun _=>stationTime) (w t) (registeredAngleD U t) Θ₀ y)
  let l := Real.sin t/2
  let k := Real.sin t/(2*registeredContactLambda t*D)
  have e : chartB S q (horizontalPack u) (horizontalPack v) =
      l*chartB K q (horizontalPack u) (horizontalPack v)+k*chartB A q (horizontalPack u) (horizontalPack v) := by
    let C : SpaceTimeModel→L[ℝ] SpaceTimeModel→L[ℝ]ℝ := l • chartB K q+k • chartB A q
    change chartB S q (horizontalPack u) (horizontalPack v)=C (horizontalPack u) (horizontalPack v)
    apply actualWrittenTwoForm_determined_by_axes
    intro i j
    simp only [C,add_apply,smul_apply,smul_eq_mul,chartB_axes]
    exact actual_curvField_same_shifted_Killing g U Φ F H w t q hf hχ h1 h2 Kread i j
  have hRank := actualRankUnscaled_real_on_arbitrary (fun _=>stationTime) (w t)
    (registeredAngleD U t) Θ₀ q (horizontalPack u) (horizontalPack v)
  rw [actualStationTime_as_axis] at hRank
  have he (z : HorizontalProduct) :
      horizontalPack (z+(W z/D) • (1,0))=
        horizontalPack z+(actualWrittenOneLinear (w t q) (horizontalPack z)/D) • eAxis 0 := by
    rw [map_add,map_smul,horizontalPack_time]
    rfl
  rw [←he u,←he v] at hRank
  dsimp only
  change chartB S q (horizontalPack u) (horizontalPack v) =
    l*sectionExteriorAt (horizontalRepackedOne (writtenStationaryY G)) x u v +
      k*chartB (fun y=>complexReMatrix (Θ₀ y)) q
        (horizontalPack (u+(W u/D) • (1,0))) (horizontalPack (v+(W v/D) • (1,0)))
  rw [e,←horizontalRepackedOne_write_ext (writtenStationaryY G) x u v hY,hRank]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalPack_time
#print axioms EMClassification.Tod4.horizontalRepackedOne_write_ext
#print axioms EMClassification.Tod4.horizontalPhysical_registered_real_repack