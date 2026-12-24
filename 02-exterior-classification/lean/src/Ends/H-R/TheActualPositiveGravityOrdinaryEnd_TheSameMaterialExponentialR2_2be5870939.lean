import C30RSeatEndsTheOneNormalizedExtremeWedgeOfTheOriginalCountedEndRosterHasItsActualEndClockAndOpenRadiusTogetherWithAllSpacetimeJetsOfBothFieldsOnExactlyTheSameCorotatingMaterialEventsR4
import C30RSeatEndsEachPositiveGravityOrdinaryEndOfTheUnchangedPhysicalCountedRosterHasAnActuallyTotallyGeodesicAngularZeroSectionForItsOwnTwoAxisMetric
import C30RSeatEndsEveryActuallyCountedPositiveGravityOrdinaryEndHasAllItsTrueMetricErrorsInTheSameAngularTimeZeroReferenceAtSharpOrdersForEveryPositiveRadiusWordR2
import C30RSeatEndsEveryActuallyCountedOrdinaryNondegenerateEndHasBoundedMeanCurvatureOnTheSameTrueSpacelikeTimeLevelsAtAllPhysicalTimesR5
import C30RTod5TheSameCountedPositiveGravityEndProducesItsOwnStationaryTemporalClockAndBothPhysicalMarginsOnTheWholeDeepLogCollarR2
import C30RSeatEndsAtPositiveNormalizedGravityTheTrueCoRotatingLogarithmicClockOfTheGenuineOrdinaryPhysicalArmAndItsActualTimeVectorConvergeWithLinearRadiusErrorToTheirStrictAbsoluteTimelikeModelPricesR3

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.ChartCovariance Tod4 WedgeEdge
open TopologicalSpace EMClassification.Tod3 EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff Matrix BigOperators
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)

def ActualPositiveOrdinaryMetricFaradayRindlerTimeAndCoframeOfOneRegisteredPhysicalEnd
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (up:Bool)(κ T:ℝ)(ch:ChartedSpace Y ↥c.val)(J:ℝ→ℝ×↥c.val→M):Prop:=
 letI:ChartedSpace Y ↥c.val:=ch
 (∀y:↥c.val,let e:=chartAt (ℝ×ℝ) y
      let b:=e y
      let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
      let mat:=X∘actualSingleNullCollarRead;let L:=mat∘gncActualLogQuadrant κ
      let z₀:=b.1 • eAxis 2+b.2 • eAxis 3
      ∃U:Opens SpaceTimeModel,z₀∈U ∧ ∃G F₀:Cov2,
        (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U ∧ ContDiffOn ℝ ∞ (fun z=>F₀ z i j) U) ∧
        (∀z∈U,(G z).det<0) ∧
        (∀z∈U,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull L H.g z ∧
          F₀ z=restMassActualNativeSpacetimeTensorPull L H.F z ∧ L z∈H.outside) ∧
        (∀z∈U,G z 0 1=1/2 ∧ G z 1 1=0 ∧ G z 1 2=0 ∧ G z 1 3=0) ∧
        ActualRegisteredNormalFormOfTheCompletedArm κ T G U ∧
        (∀z∈U,z 0=0∨z 1=0→let x:=gncActualMeanSmoothQuadrantCore κ z
          G z 2 2=restMassActualNativeSpacetimeTensorPull mat H.g x 2 2 ∧
          G z 2 3=restMassActualNativeSpacetimeTensorPull mat H.g x 2 3 ∧
          G z 3 3=restMassActualNativeSpacetimeTensorPull mat H.g x 3 3) ∧
        (∀z∈U,z 0=0→z 1=0→∀i j:Ix4,(i=2∨i=3)→(j=2∨j=3)→christoffel G z 0 i j=0 ∧ christoffel G z 1 i j=0)) ∧
 (∀y:↥c.val,let e:=chartAt (ℝ×ℝ) y;let b:=e y
 let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
 let K:=actualSingleNullCollarRead;let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
 let limit:=fun z:SpaceTimeModel=>g (actualNHReferenceRadialScaleCL 0 z)
 let err:=fun (i j:Ix4)(z:SpaceTimeModel)=>let L:=positiveGaussianCoframeWriters κ (positiveMaterialRadius κ z)
  (L.transpose*g z*L) i j-positiveGaussianCoframeFoot κ (limit z 2 2) (limit z 2 3) (limit z 3 3) i j
 ∃w:ℝ,0<w ∧ ∃d:ℝ,0<d ∧ Metric.closedBall b d⊆e.target ∧
 (∀z:SpaceTimeModel,axisRead 1 z∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball b d→X (K z)∈H.outside) ∧
 ∀(i j:Ix4)(I:List Ix4),∃B:ℝ,0≤B ∧
 ∀z:SpaceTimeModel,axisRead 1 z∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball b d→
 |positiveMaterialWord κ 0 I (err i j) z|≤B*positiveMaterialRadius κ z^(positiveGaussianCoframeOrder i j)) ∧
 (let X:=fun (i:↥c.val)=>((fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,(chartAt (ℝ×ℝ) i).symm z.2.2))∘actualSingleNullCollarRead)∘gncActualLogQuadrant κ
    let foot:=fun (i:↥c.val)(r:ℝ)(y:↥c.val)=>nativeArmNormalCoord i ((r,r),y)
    ActualOriginalTubeUniformTimeLevelCurvature H X foot) ∧
 (∀y:↥c.val,let p:=chartAt Y y
  let X:=fun z:ℝ×(ℝ×Y)=>J z.1 (z.2.1,p.symm z.2.2)
  let K:=actualSingleNullCollarRead
  let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
  let τ:=fun z:E=>axisRead 0 z-(2*κ)⁻¹*Real.log (axisRead 1 z)
  ∃a>0,Metric.closedBall (p y) a⊆p.target ∧ ∃w>0,∃C≥0,
   ∀z:E,(K z).1∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball (p y) a→
   let r:=axisRead 1 z
   let s:=2*r/κ
   let β:=frameTwoEval (g z)⁻¹ (chartPartial τ z) (chartPartial τ z)
   |g z 0 0/s+κ^2|≤C*r ∧ |s*β+1/κ^2|≤C*r) ∧
 ∀θ:ℝ,∀adm:RestActualOriginalPhysicalEndReceipt H θ,∃w>0,
  let U:Set (OrbitSpace H.flow H.outside):={q|q∈e.source∧Real.exp (-(e q).1)<w}
  ∃C:C30RTod5ActualDeepEndClock adm U (fun q=>(e q).1),∀r∈Ioo (0:ℝ) w,∀s:ℝ,∀y:↥c.val,
       C.t (J r (s,y))=orientedStationaryTime up (s-(2*κ)⁻¹*Real.log r) ∧ C.ell (J r (s,y))= -Real.log r

theorem the_one_counted_ordinary_end_at_positive_gravity_has_its_own_true_clock_and_time_leg_its_sharp_metric_and_faraday_quadrant_and_its_uniform_mean_curvature_in_all_time_translates
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)
 (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)(Tp:0<T)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N κ)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))(b:ℝ)(bp:0<b)(ba:b<D.a)
 (target:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
 (read:∀a,-Real.log b<a→∀y:↥c.val,∃v:↥(Ioo (0:ℝ) D.a),
        v.val=Real.exp (-a) ∧ e.symm (a,y)=D.b (v,y)):
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 (∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃hit:J v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),hit⟩)→
 ActualPositiveOrdinaryMetricFaradayRindlerTimeAndCoframeOfOneRegisteredPhysicalEnd R c e up κ T ch J:=by
 classical
 intro Q J base
 letI:ChartedSpace Y ↥c.val:=ch
 refine ⟨the_same_counted_positive_gravity_ordinary_end_has_a_totally_geodesic_angular_zero_section_in_its_own_nonsingular_two_axis_metric_and_charged_extension R c up T Tp D ch u V N κ kp model,
   each_genuine_counted_positive_gravity_end_has_all_its_physical_scaled_word_estimates_against_the_time_zero_screen_of_its_own_original_normalized_gaussian_exponential R c up T Tp D ch u V N κ kp model,
   every_counted_ordinary_nondegenerate_physical_end_has_bounded_mean_curvature_on_every_genuine_stationary_translate_of_its_actual_balanced_time_level R c up T Tp D ch u V N κ kp model,?_,?_⟩
 · intro y p X K g τ
   obtain ⟨O,op,pt,en,δ,dp,field,_,_⟩:=model.1 y
   obtain ⟨a,ap,around,w,wp,_,C,np,price⟩:=
     a_positive_normalized_ordinary_physical_arm_itself_pays_the_strict_absolute_scaled_inverse_and_vector_prices_for_its_logarithmic_co_rotating_time_uniformly_on_all_material_times H X κ T (orientedStationaryTime up T) δ O kp Tp dp op (p y) pt field
   exact ⟨a,ap,around.trans en,w,wp,C,np,price⟩
 · intro θ adm
   let L:SpaceTimeModel≃L[ℝ]C30RTod5GaussianChartModel:=ContinuousLinearEquiv.ofFinrankEq (by simp [SpaceTimeModel,C30RTod5GaussianChartModel,Module.finrank_prod])
   exact c30rTod5_the_actual_counted_positive_gravity_end_pays_its_whole_native_log_clock_its_future_cone_and_its_original_log_depth R c up T κ Tp kp D ch u V N model adm L e b bp ba target read base
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_one_counted_ordinary_end_at_positive_gravity_has_its_own_true_clock_and_time_leg_its_sharp_metric_and_faraday_quadrant_and_its_uniform_mean_curvature_in_all_time_translates
