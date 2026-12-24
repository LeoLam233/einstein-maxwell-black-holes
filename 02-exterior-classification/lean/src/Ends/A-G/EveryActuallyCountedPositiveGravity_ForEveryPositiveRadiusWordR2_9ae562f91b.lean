import C30RSeatEndsTheOneActualPositiveGravityMaterialArmHasTheSharpNormalMixedAndScreenCoframeOrdersForEveryActualLogRadialTimeAndAngularWordAtAllRealTimesR4
import C30RSeatEndsTheTrueMaterialScreenOfEachNormalizedPhysicalGeneratorIsItsOwnTimeZeroAngularMetricAtEveryPointOfTheWholeOldHorizonSheetR2
import C30RSeatEndsTheSameUnitCountedOrdinaryExponentialAtPositiveGravityHasItsOwnSmoothTwoAxisMetricAndFaradayModelWithTheActualExteriorQuadrantAndTheOriginalLabelledClockR2
open Set Filter Function Topology
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3 ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
open SpinClifford StationaryRicci ChartCovariance
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem words_agree_on_the_material_open_room (κ:ℝ)(U:Set SpaceTimeModel)(uo:IsOpen U)
 (f g:SpaceTimeModel→ℝ)(eq:EqOn f g U)(I:List Ix4):
 EqOn (positiveMaterialWord κ 0 I f) (positiveMaterialWord κ 0 I g) U:=by
 induction I with
 | nil=>exact eq
 | cons i I ih=>
   intro z hz
   have z0:positiveMaterialScaledLine κ i z 0=z:=by by_cases h:i=1 <;> simp [positiveMaterialScaledLine,h]
   have cont:Continuous (positiveMaterialScaledLine κ i z):=by
     unfold positiveMaterialScaledLine
     by_cases h:i=1 <;> simp only [h,↓reduceIte] <;> fun_prop
   have inside:∀ᶠ s:ℝ in 𝓝 0,positiveMaterialScaledLine κ i z s∈U:=cont.continuousAt.eventually (uo.mem_nhds (z0.symm ▸ hz))
   apply Filter.EventuallyEq.deriv_eq
   filter_upwards [inside] with s hs
   simp only [ih hs]

/-- Uniformity is in all real material times, with the *single* zero-time
metric of the actual labelled horizon surface as limiting angular metric.
Both the source chart and its coframe come from this very counted D.P/V/N. -/
theorem each_genuine_counted_positive_gravity_end_has_all_its_physical_scaled_word_estimates_against_the_time_zero_screen_of_its_own_original_normalized_gaussian_exponential
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace (ℝ×ℝ) ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀y:↥c.val,let e:=chartAt (ℝ×ℝ) y;let b:=e y
 let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
 let K:=actualSingleNullCollarRead;let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
 let limit:=fun z:SpaceTimeModel=>g (actualNHReferenceRadialScaleCL 0 z)
 let E:=fun (i j:Ix4)(z:SpaceTimeModel)=>let L:=positiveGaussianCoframeWriters κ (positiveMaterialRadius κ z)
  (L.transpose*g z*L) i j-positiveGaussianCoframeFoot κ (limit z 2 2) (limit z 2 3) (limit z 3 3) i j
 ∃w:ℝ,0<w ∧ ∃d:ℝ,0<d ∧ Metric.closedBall b d⊆e.target ∧
 (∀z:SpaceTimeModel,axisRead 1 z∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball b d→X (K z)∈H.outside) ∧
 ∀(i j:Ix4)(I:List Ix4),∃B:ℝ,0≤B ∧
 ∀z:SpaceTimeModel,axisRead 1 z∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball b d→
 |positiveMaterialWord κ 0 I (E i j) z|≤B*positiveMaterialRadius κ z^(positiveGaussianCoframeOrder i j):=by
 letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
 intro Q J y e b X K g limit E
 obtain ⟨O,op,bo,ot,δ,dp,field,jets,doc⟩:=model.1 y
 let W:= K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
 have wo:IsOpen W:=(isOpen_Ioo.prod (isOpen_univ.prod op)).preimage K.continuous
 let old:=fun (i j:Ix4)(z:SpaceTimeModel)=>let L:=positiveGaussianCoframeWriters κ (positiveMaterialRadius κ z)
  let m:=g (gncActualRadialFoot z);(L.transpose*g z*L) i j-positiveGaussianCoframeFoot κ (m 2 2) (m 2 3) (m 3 3) i j
 have same:=the_original_normalized_Gaussian_screen_at_every_material_time_is_the_same_time_zero_metric_of_the_same_collar_label H X κ T (orientedStationaryTime up T) δ O field jets
 have eq(i j:Ix4):EqOn (E i j) (old i j) W:=by
   intro z hz
   have e00:g (gncActualRadialFoot z) 2 2=limit z 2 2:=same z hz 0 0
   have e01:g (gncActualRadialFoot z) 2 3=limit z 2 3:=same z hz 0 1
   have e11:g (gncActualRadialFoot z) 3 3=limit z 3 3:=same z hz 1 1
   simp only [E,old,e00,e01,e11]
 obtain ⟨v,vp,d,dr,en,full⟩:=
   the_true_physical_nondegenerate_normal_mixed_and_angular_metric_errors_on_the_original_material_chart_have_their_sharp_orders_under_all_fixed_scaled_words_at_all_real_times H X κ T (orientedStationaryTime up T) δ kp tp dp O op b bo field
 refine ⟨min v δ,lt_min vp dp,d,dr,en.trans ot,?_,?_⟩
 · intro z hz h
   exact doc _ ⟨hz.1,hz.2.trans_le (min_le_right ..)⟩ _ (en (Metric.ball_subset_closedBall h)) _
 · intro i j I
   obtain ⟨B,np,cost⟩:=full i j I
   refine ⟨B,np,?_⟩;intro z hz ang
   have zw:z∈W:=⟨⟨(neg_lt_zero.mpr dp).trans hz.1,hz.2.trans_le (min_le_right ..)⟩,mem_univ _,en (Metric.ball_subset_closedBall ang)⟩
   rw [words_agree_on_the_material_open_room κ W wo (E i j) (old i j) (eq i j) I zw]
   exact cost z ⟨hz.1,hz.2.trans_le (min_le_left ..)⟩ ang
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_genuine_counted_positive_gravity_end_has_all_its_physical_scaled_word_estimates_against_the_time_zero_screen_of_its_own_original_normalized_gaussian_exponential
