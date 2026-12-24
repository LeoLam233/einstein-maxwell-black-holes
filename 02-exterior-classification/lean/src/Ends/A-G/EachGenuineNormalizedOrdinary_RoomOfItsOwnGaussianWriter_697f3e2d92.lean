import C30RSeatEndsTheActualStationaryErnstFamilyOfAnOriginalFiniteHorizonRoomHasOneCommonOpenReflectionExtensionForAllParametersBeforeTakingAnyOppositePhysicalLimit
import C30RSeatEndsEachOriginalOrdinarySharpRindlerRoomCarriesItsActualStationaryReturnInTheSameGaussianWriterBeforeItsPhysicalTimeZeroRatioIsRead
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- Instance on one original R20 ordinary normalized end, using its actual
material exponential, its own period, and the actual ADM Ernst data. -/
theorem a_genuinely_normalized_ordinary_positive_gravity_end_supplies_a_single_signed_reflection_room_of_its_true_maximal_graph_ambient_Ernst_family_in_each_of_its_original_angular_coordinates
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀i:↥c.val,∃A:ActualNativeGaussianFermiWriter H J κ T i,∃W:OriginalCountedSignedSharpOrdinaryRoom Qe adm A,
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀s∈Icc (0:ℝ) 1,let B:=actualFaceNullBlendedMetric (W.g s)
 (∀k l,ContDiffOn ℝ ∞ (fun z=>B z k l) U) ∧ actualGraphFaceMetricPull B=B ∧
 (∀z∈U,0≤z 0→0≤z 1→B z=W.g s z) ∧
 ∀z∈U,0<z 0→0<z 1→B z=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s) z:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J i
 obtain ⟨A,_,_,ret,⟨W⟩⟩:=every_actual_ordinary_positive_gravity_end_keeps_its_original_stationary_motion_and_real_period_on_the_identical_sharp_material_room adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 refine ⟨A,W,?_⟩
 intro p
 have pk:p∈W.K:=W.cast_foot i W.center
 have po:p∈W.O:=by simpa only [zero_smul,add_zero] using W.inside p pk 0 ⟨le_rfl,W.pos.le⟩
 exact one_and_the_same_original_signed_room_reflects_every_member_of_the_actual_stationary_canonical_family_and_reads_its_unchanged_true_spacetime_tensor_on_the_entire_positive_wedge H Qe (actualArmSpacetimeRead J κ i) (orientedStationaryTime up T) (Real.exp (κ*T)) (Real.one_lt_exp_iff.mpr (mul_pos kp tp)) W.O
   (fun z h z0 z1=>let t:=A.raw z (W.domain h) z0 z1;⟨t.1.1,t.2.1⟩)
   (fun z h=>ret z (W.domain h)) W.g W.physical W.signed p po (W.origin p pk).1 (W.origin p pk).2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuinely_normalized_ordinary_positive_gravity_end_supplies_a_single_signed_reflection_room_of_its_true_maximal_graph_ambient_Ernst_family_in_each_of_its_original_angular_coordinates
