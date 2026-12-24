import C30RSeatEndsEveryOriginalChargedGaussianRoomOnTheSameCountedZeroGravityWriterHasTheFullUniformAllOrderLinearMetricAndFaradayPriceToItsOwnEightPhysicalFieldsR5
import C30RSeatEndsOneTrueOriginalPeriodOfTheGaussianSourceUpgradesEveryCompactRescaledMetricOrFaradayJetEstimateToAllRealMaterialTimesInThatSameAnnulus
import C30RSeatEndsTheVerySameEightGenuineLimitingGaussianReadingsGiveExactTimeTranslationAndAllPositiveDilationSymmetriesOfTheirFullMetricAndFaradayFormR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]


private theorem originalMaterialTimeAndResidualCompleteTheirOriginalNativeFourVector (z:E):
 originalChargedNativePhaseVector (axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z)=z:=by
 ext i;fin_cases i <;>simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
private theorem genuineMaterialFiniteTimeSliceOfTheFullRadialAndAngularAnnulusIsCompact (T:ℝ)(K:Set (ℝ×Ω))(kc:IsCompact K):
 IsCompact {z∈{q:E|(axisRead 1 q,chargedGaussianAngleProjection q)∈K}|axisRead 0 z∈Icc (0:ℝ) T}:=by
 let F:=originalChargedNativePhaseVector
 have fc:Continuous F:=by unfold F originalChargedNativePhaseVector;fun_prop
 have eq:F '' (Icc (0:ℝ) T×ˢK)={z∈{q:E|(axisRead 1 q,chargedGaussianAngleProjection q)∈K}|axisRead 0 z∈Icc (0:ℝ) T}:=by
  ext z;constructor
  · rintro ⟨p,⟨ht,hk⟩,rfl⟩
    have r:axisRead 1 (F p)=p.2.1:=by simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    have t:axisRead 0 (F p)=p.1:=by simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    have y:chargedGaussianAngleProjection (F p)=p.2.2:=by ext <;>simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
    exact ⟨by change (axisRead 1 (F p),chargedGaussianAngleProjection (F p))∈K;rw [r,y];exact hk, t.symm ▸ ht⟩
  · rintro ⟨hz,ht⟩
    exact ⟨(axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z),⟨ht,hz⟩,originalMaterialTimeAndResidualCompleteTheirOriginalNativeFourVector z⟩
 rw [←eq];exact (isCompact_Icc.prod kc).image fc

/-- The same original g,F approach their own eight-field near-horizon
solution with one bound for each four-dimensional word, uniform for
all real material times and a compact spatial annulus. -/
theorem every_charged_original_limit_room_of_the_same_counted_degenerate_material_end_has_its_full_linear_g_and_F_error_at_all_four_orders_of_any_native_word_uniformly_for_every_real_time
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀(i:↥c.val)(A:OriginalNativeChargedHorizonRoom H j i),originalHorizonDataDependOnTheSameActualAngularPlane A.A→
 let Y:=originalChargedGaussianAngularWriter j i
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g
 let F:=restMassActualNativeSpacetimeTensorPull Y H.F

 ∃w>0,∃d>0,w≤A.w ∧ d≤A.d ∧
 let U:=originalChargedGaussianWrittenRoom w (Metric.ball (chartAt Ω i i) d)
 ∀K:Set (ℝ×Ω),IsCompact K→K⊆Ioo (-w) w×ˢMetric.ball (chartAt Ω i i) d→
 let S:={z:E | (axisRead 1 z,chargedGaussianAngleProjection z)∈K}
 ∀k l:Ix4,GenuineCompactMaterialJetLimit U S (fun ε z=>actualCoordinatePull (actualNHDilation ε) g z k l) (fun z=>A.A.metric z k l) ∧
   GenuineCompactMaterialJetLimit U S (fun ε z=>actualCoordinatePull (actualNHDilation ε) F z k l) (fun z=>A.A.field z k l):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 intro Q j i A angular Y g F
 obtain ⟨a,ap,b,bp,aw,bd,price⟩:=every_actual_charged_room_of_the_original_counted_Gaussian_has_the_linear_price_in_every_native_word_of_its_same_physical_metric_and_Faraday_limits R c up T tp D ch u V N model i A
 obtain ⟨O,oo,bO,_,δ,dp,field,_,_⟩:=model.1 i
 obtain ⟨_,_,_,_,_,_,_,_,_,per⟩:=field.1
 let y:=chartAt Ω i i
 obtain ⟨d₀,d₀p,dO⟩:=Metric.isOpen_iff.mp oo y bO
 let w:=min a δ;let d:=min b d₀
 let U:=originalChargedGaussianWrittenRoom w (Metric.ball y d)
 let W:=originalChargedGaussianWrittenRoom δ O
 let U₀:=originalChargedGaussianWrittenRoom a (Metric.ball y b)
 have UO:IsOpen U:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
 have inc:U⊆U₀:=fun z h=>⟨⟨(neg_le_neg (min_le_left _ _)).trans_lt h.1.1,h.1.2.trans_le (min_le_left _ _)⟩,h.2.1,Metric.ball_subset_ball (min_le_left _ _) h.2.2⟩
 have inp:U⊆W:=fun z h=>⟨⟨(neg_le_neg (min_le_right _ _)).trans_lt h.1.1,h.1.2.trans_le (min_le_right _ _)⟩,h.2.1,dO (Metric.ball_subset_ball (min_le_right _ _) h.2.2)⟩
 have dil(ε:ℝ)(ep:ε∈Ioo (0:ℝ) 1)(z:E)(Z:z∈U):actualNHDilation ε z∈W:=by
   obtain ⟨_,rr,aa,bb⟩:=actualNH_same_native_dilation_axis_reads ε z
   have F₀:=inp Z
   have xr:axisRead 1 z∈Ioo (-δ) δ:=F₀.1
   have small:|ε*axisRead 1 z|<δ:=by rw [abs_mul,abs_of_pos ep.1];exact ((mul_le_mul_of_nonneg_right ep.2.le (abs_nonneg _)).trans_eq (one_mul _)).trans_lt (abs_lt.mpr xr)
   have yy:chargedGaussianAngleProjection (actualNHDilation ε z)=chargedGaussianAngleProjection z:=Prod.ext aa bb
   change axisRead 1 (actualNHDilation ε z)∈Ioo (-δ) δ ∧ axisRead 0 (actualNHDilation ε z)∈(univ:Set ℝ) ∧ chargedGaussianAngleProjection (actualNHDilation ε z)∈O
   rw [rr,yy];exact ⟨abs_lt.mp small,mem_univ _,F₀.2.2⟩
 have shR(z:E)(s:ℝ):axisRead 1 (z+s • eAxis 0)=axisRead 1 z:=by simp [axisRead,eAxis]
 have shA(z:E)(s:ℝ):chargedGaussianAngleProjection (z+s • eAxis 0)=chargedGaussianAngleProjection z:=by ext <;>simp [chargedGaussianAngleProjection,axisRead,eAxis]
 have tu:∀z∈U,∀s:ℝ,z+s • eAxis 0∈U:=by
   intro z Z s
   change axisRead 1 (z+s • eAxis 0)∈Ioo (-w) w ∧ axisRead 0 (z+s • eAxis 0)∈(univ:Set ℝ) ∧ chargedGaussianAngleProjection (z+s • eAxis 0)∈Metric.ball y d
   rw [shR,shA];exact ⟨Z.1,mem_univ _,Z.2.2⟩
 have one(k:Ix4):actualNHDilationWeights 1 k=1:=by fin_cases k <;>norm_num [actualNHDilationWeights]
 have fix(z:E)(s:ℝ):A.A.metric (z+s • eAxis 0)=A.A.metric z ∧ A.A.field (z+s • eAxis 0)=A.A.field z:=by
   have h(k l:Ix4):=the_same_physical_charged_gaussian_limit_preserves_each_metric_and_Faraday_component_for_a_true_time_translation_and_radial_dilation_at_the_same_angle A.A angular 1 one_ne_zero z (z+s • eAxis 0) (shA z s) (by rw [one_mul,shR]) k l
   constructor <;>ext k l
   · simpa only [one,one_mul,mul_one] using (h k l).1
   · simpa only [one,one_mul,mul_one] using (h k l).2
 have both(ε:ℝ)(ep:ε∈Ioo (0:ℝ) 1)(z:E)(Z:z∈U):g (actualNHDilation ε z+T • eAxis 0)=g (actualNHDilation ε z) ∧ F (actualNHDilation ε z+T • eAxis 0)=F (actualNHDilation ε z):=per _ (dil ε ep z Z)
 have shrink {K:Set E}{f:ℝ→E→ℝ}{h:E→ℝ}(r:GenuineCompactMaterialJetLimit U₀ K f h):GenuineCompactMaterialJetLimit U K f h:=
  ⟨fun ε ep=>(r.smooth ε ep).mono inc,r.limit.mono inc,r.rate⟩
 refine ⟨w,lt_min ap dp,d,lt_min bp d₀p,(min_le_left _ _).trans aw,(min_le_left _ _).trans bd,?_⟩
 intro UU K kc sub S k l
 have sk:S⊆U:=fun z Z=>⟨(sub Z).1,mem_univ _,(sub Z).2⟩
 have st:∀z∈S,∀s:ℝ,z+s • eAxis 0∈S:=by intro z Z s;change (axisRead 1 (z+s • eAxis 0),chargedGaussianAngleProjection (z+s • eAxis 0))∈K;rw [shR,shA];exact Z
 have compact:=genuineMaterialFiniteTimeSliceOfTheFullRadialAndAngularAnnulusIsCompact T K kc
 constructor
 · exact all_native_jet_errors_of_the_same_periodic_original_material_tensor_are_linear_uniformly_over_all_true_gaussian_times_of_its_actual_spatial_annulus g A.A.metric T tp U S UO sk tu st compact (fun ε ep z Z=>(both ε ep z Z).1) (fun z _ s=>(fix z s).1) (fun K hp hu i j=>shrink (price K hp (hu.trans inc) i j).1) k l
 · exact all_native_jet_errors_of_the_same_periodic_original_material_tensor_are_linear_uniformly_over_all_true_gaussian_times_of_its_actual_spatial_annulus F A.A.field T tp U S UO sk tu st compact (fun ε ep z Z=>(both ε ep z Z).2) (fun z _ s=>(fix z s).2) (fun K hp hu i j=>shrink (price K hp (hu.trans inc) i j).2) k l
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_charged_original_limit_room_of_the_same_counted_degenerate_material_end_has_its_full_linear_g_and_F_error_at_all_four_orders_of_any_native_word_uniformly_for_every_real_time
