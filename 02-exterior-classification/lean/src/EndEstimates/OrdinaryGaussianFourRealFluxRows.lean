import C30RTod6SamePhysicalFiniteFaceFourMixedForms
import C30RSeatEndsTheOneCountedOrdinaryPositiveGravityEndHasItsOwnTrueTwoAxisGaussianWriterWithTheActualPhysicalStationaryMotionAndOriginalAngularScreenBeforeItsErnstDeformationR3
import C30RSeatEndsTheVerySameTruePositiveOrdinaryGaussianKeepsItsThreeContinuousSignedPotentialTracesWithTheGenuineStationaryVectorAndTheUnchangedCanonicalTensor
import C30RSeatEndsBothActualSpacetimeTensorsInTheSameTrueRindlerRoomExtendThroughItsOppositeQuadrantWithTheirOwnPreciseNormalComponentSignsWithoutAddingAnyOppositePointToTheDOC
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ × ℝ
local notation "D4" => Matrix Ix4 Ix4 ℝ
local notation "Sg" => actualGraphFaceMetricSign
local notation "Rr" => actualFaceReflectLinear

local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem tod6_ordinary_scaledColumns(a:ℝ)(i:Ix4):gncActualFourQuadrantBoostCL a (eAxis i)=actualFaceBoostScalar a i • eAxis i:=by
 have e:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a 0
 rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a 0).fderiv] at e
 fin_cases i
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.2


private theorem tod6_ordinary_zeroNormal(z:E)(hz:actualGraphNormalRadius z=0):z 0=0 ∧ z 1=0:=by
 have jp:=actualFaceReflectLinear_fixes_axis z hz
 have each(n:Ix4)(rn:actualGraphFaceMetricSign n=(-1:ℝ)):z n=0:=by
   have hn:=congrArg (fun x:E=>x n) jp
   change actualFaceReflectLinear z n=z n at hn
   rw [actualFaceReflectLinear_slot,rn] at hn;linarith
 exact ⟨each 0 rfl,each 1 rfl⟩

private theorem tod6_ordinary_ambientAxis (i:Ix4):actualFaceAmbientAxis i=eAxis i:=by
 apply PiLp.ext;intro j
 rw [actualFaceAmbientAxis_read]
 by_cases h:j=i
 · subst j;simp [eAxis]
 · simp [eAxis,h,Ne.symm h]


private theorem tod6_ordinary_flow_flips_two_normals
 [ChartedSpace Ω C][IsManifold PC ∞ C]
 (up:Bool)(κ:ℝ)(P:ℝ×C→C)(i:C)(s:ℝ)(z:E):
 Rr (originalSignedAngularBoostInTheTrueMaterialPlane up κ P i (s,z))=
 originalSignedAngularBoostInTheTrueMaterialPlane up κ P i (s,Rr z):=by
 apply PiLp.ext;intro j
 fin_cases j <;> simp [originalSignedAngularBoostInTheTrueMaterialPlane,nativeArmNormalCoord,
   actualFaceReflectLinear_slot,show Sg 0=(-1:ℝ) by rfl,show Sg 1=(-1:ℝ) by rfl,
   show Sg 2=(1:ℝ) by rfl,show Sg 3=(1:ℝ) by rfl,eAxis]
 <;> ring

/-- Both time signs and every angular point use the original material exponential,
original generator and original orientation; the two normalized charges do not
need to be independently extended through a spacetime vertex. -/
theorem c30rTod6_the_one_genuine_positive_ordinary_Gaussian_room_has_vanishing_measured_Maxwell_dual_and_Komar_mixed_rows_in_its_own_original_positive_exterior
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀i:↥c.val, ∃A:ActualNativeGaussianFermiWriter H J κ T i,
 let X:=actualArmSpacetimeRead J κ i
 let p:=nativeArmOriginalCenter i
 let P:=fun w:ℝ×↥c.val=>D.P.eval w.1 w.2
 let v:=genuineMaterialActionGenerator (originalSignedAngularBoostInTheTrueMaterialPlane up κ P i)
 let g:=actualFaceNullBlendedMetric A.G
 let f:=actualFaceNullBlendedMetric A.F
 ∃O:Opens E,p∈O ∧ (O:Set E)⊆A.O ∧ (∀q∈O,q 0=0→q 1=0→c30rTod6PhysicalEndMixedRows g f (writtenKillingTwo g v) q) ∧
 (∀z∈O,(g z).det<0) ∧ (∀k l,ContDiffOn ℝ ∞ (fun z=>g z k l) O ∧ ContDiffOn ℝ ∞ (fun z=>f z k l) O) ∧
 ContDiffOn ℝ ∞ v O ∧
 ∀z∈O,0<z 0→0<z 1→ ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside ∧
 g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧
 f z=restMassActualNativeSpacetimeTensorPull X H.F z ∧ mfderiv STModel STModel X z (v z)=H.T (X z) ∧
 writtenKillingTwo g v z=restMassActualNativeSpacetimeTensorPull X (actualExteriorOne (fun q=>H.g q (H.T q))) z:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J i
 obtain ⟨A,foot,act,ret⟩:=the_same_normalized_positive_gravity_ordinary_material_end_owns_a_complete_signed_Rindler_field_reader_on_each_original_angular_room_and_the_real_stationary_action_at_all_times R c up T tp D ch u V N κ kp model i
 refine ⟨A,?_⟩
 intro X p P v g f
 let B:=originalSignedAngularBoostInTheTrueMaterialPlane up κ P i
 let a:=Real.exp (κ*T)
 let t₀:=orientedStationaryTime up T
 have gt:1<a:=Real.one_lt_exp_iff.mpr (mul_pos kp tp)
 have p0:p 0=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 have p1:p 1=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 have move(z:E)(hz:z∈A.O)(_h:gncActualFourQuadrantBoostCL a z∈A.O)(za:0<z 0)(zb:0<z 1):
    X (gncActualFourQuadrantBoostCL a z)=H.flow.eval t₀ (X z):=by
  rw [gnc_actual_four_quadrant_boost_is_same_linear_map]
  exact ret z hz za zb
 have both:=both_actual_tensors_have_their_one_sided_boost_weight_on_each_genuine_positive_point_near_a_closed_angular_mark H X t₀ a gt A.O A.G A.F A.differentiable
    (fun z hz za zb=>let r:=A.raw z hz za zb;⟨r.1,r.2.2⟩) move
 have ah(k:Ix4):gncActualFourQuadrantBoostCL a (actualFaceAmbientAxis k)=actualFaceBoostScalar a k • actualFaceAmbientAxis k:=by
  rw [tod6_ordinary_ambientAxis,tod6_ordinary_scaledColumns]
 have fixed(z:E)(_hz:z∈A.O)(axis:actualGraphNormalRadius z=0):gncActualFourQuadrantBoostCL a z=z:=by
  obtain ⟨h0,h1⟩:=tod6_ordinary_zeroNormal z axis
  exact (gnc_actual_four_quadrant_boost_is_same_linear_map a z).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a z h0 h1)
 have pa:actualGraphNormalRadius p=0:=by simp [actualGraphNormalRadius,p0,p1]
 obtain ⟨U,pu,uu,rev,field⟩:=one_fixed_open_symmetric_physical_room_about_the_true_or_virtual_corner_keeps_every_original_positive_wedge_return_field_with_all_its_own_smooth_spacetime_slots A.O p A.center pa
 have hit(z:E)(hz:z∈A.O)(axis:actualGraphNormalRadius z=0)(k l:Ix4):=both {z} (singleton_subset_iff.mpr hz)
    (fun q h=>by have hq:q=z:=mem_singleton_iff.mp h;rw [hq];exact tod6_ordinary_zeroNormal z axis) z (mem_singleton _) k l
 obtain ⟨bg,ig,cg⟩:=field A.G a gt _ ah fixed (fun k l=>(A.differentiable k l).1)
    (fun z hz zr k l=>(hit z hz zr k l).mono (fun _ h h0 h1=>(h h0 h1).1))
 obtain ⟨bf,iffF,cf⟩:=field A.F a gt _ ah fixed (fun k l=>(A.differentiable k l).2)
    (fun z hz zr k l=>(hit z hz zr k l).mono (fun _ h h0 h1=>(h h0 h1).2))
 have ps:ContMDiff (RModel.prod PC) PC ∞ P:=model.2.2.2.2.2.2.2.2.1
 have boost(z:E)(hz:z∈A.O):=the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part H J up κ kp.ne' P ps D.P.zero i z (foot z hz)
 let Pos:Set E:=(A.O:Set E)∩{z:E|0<z 0∧0<z 1}
 obtain ⟨vs,phys⟩:=the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector H X B A.O Pos (fun z hz=>(boost z hz).1)
    inter_subset_left (fun z hz=>(A.raw z hz.1 hz.2.1 hz.2.2).1.1) (fun z hz=>(boost z hz.1).2.1)
    (fun z hz=>(boost z hz.1).2.2 hz.2.1 hz.2.2 (act z hz.1 hz.2.1 hz.2.2))
 have velocity(z:E)(hz:z∈A.O):HasDerivAt (fun s=>B (s,z)) (v z) 0:=by
  let path:ℝ→ℝ×E:=fun t=>(t,z)
  have h:HasDerivAt path ((1,0):ℝ×E) 0:=(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)
  exact ((boost z hz).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h
 have par(z:E)(hz:z∈U):Rr (v z)=v (Rr z):=by
  have h:=actualFaceReflectLinear.hasFDerivAt.comp_hasDerivAt 0 (velocity z (uu hz))
  have e:(Rr ∘ fun s:ℝ=>B (s,z))=(fun s=>B (s,Rr z)):=funext (fun s=>tod6_ordinary_flow_flips_two_normals up κ P i s z)
  rw [e] at h
  exact h.unique (velocity _ (uu (rev hz)))
 have pd:(g p).det<0:=by rw [show g p=A.G p from cg p pu p0.ge p1.ge];exact A.negative p A.center
 have cont:ContinuousAt g p:=continuousAt_pi.mpr (fun k=>continuousAt_pi.mpr (fun l=>((bg k l).contDiffAt (U.isOpen.mem_nhds pu)).continuousAt))
 have neg:∀ᶠz in 𝓝 p,(g z).det<0:=((continuous_id.matrix_det.continuousAt.comp cont).tendsto).eventually (Iio_mem_nhds pd)
 have goodRoom:((U:Set E)∩{z:E|(g z).det<0})∈𝓝 p:=inter_mem (U.isOpen.mem_nhds pu) neg
 obtain ⟨r,rp,small⟩:=Metric.mem_nhds_iff.mp goodRoom
 let O:Opens E:=⟨ball p r,isOpen_ball⟩
 have ou:(O:Set E)⊆U:=fun _ hz=>(small hz).1
 have oa:(O:Set E)⊆A.O:=ou.trans uu
 have four(q:E)(hq:q∈O)(q0:q 0=0)(q1:q 1=0):c30rTod6PhysicalEndMixedRows g f (writtenKillingTwo g v) q:=by
  have qu:q∈U:=ou hq
  have qa:actualGraphNormalRadius q=0:=by simp [actualGraphNormalRadius,q0,q1]
  have qr:Rr q=q:=actualFaceReflectLinear_fixes_axis q qa
  have sk:=c30rTod6_the_genuine_Komar_two_form_has_no_mixed_slots_at_the_virtual_or_actual_center g v U U.isOpen q qu qr ig par bg (vs.mono uu)
  exact c30rTod6_all_four_measured_forms_kill_the_two_normal_directions_against_every_angular_tangent g f (writtenKillingTwo g v) q (small hq).2
    (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis g q qr ig)
    (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis f q qr iffF) sk
 let P₀:Set E:=(O:Set E)∩{z:E|0<z 0∧0<z 1}
 have op:IsOpen P₀:=O.isOpen.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have oo:P₀⊆O:=fun _ hz=>hz.1
 have read(z:E)(hz:z∈P₀):g z=restMassActualNativeSpacetimeTensorPull X H.g z:=
  (cg z (ou hz.1) hz.2.1.le hz.2.2.le).trans (A.raw z (oa hz.1) hz.2.1 hz.2.2).2.2.1
 have js:ContMDiffOn STModel STModel ∞ X P₀:=fun z hz=>(A.raw z (oa hz.1) hz.2.1 hz.2.2).1.1.contMDiffWithinAt
 have K:=the_genuine_original_Komar_form_on_a_signed_or_completed_end_is_the_actual_exterior_derivative_of_its_own_written_stationary_covector_on_every_true_positive_point H X P₀ op js g v
      (fun k l=>(bg k l).mono (oo.trans ou)) (vs.mono (oo.trans oa)) read
      (fun z hz=>phys z ⟨oa hz.1,hz.2⟩)
 refine ⟨O,Metric.mem_ball_self rp,oa,four,fun z hz=>(small hz).2,fun k l=>⟨(bg k l).mono ou,(bf k l).mono ou⟩,vs.mono oa,?_⟩
 intro z hz za zb
 have ar:=A.raw z (oa hz) za zb
 exact ⟨ar.1.1,ar.2.1,read z ⟨hz,za,zb⟩,(cf z (ou hz) za.le zb.le).trans ar.2.2.2,
    phys z ⟨oa hz,za,zb⟩,K ⟨hz,za,zb⟩⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_one_genuine_positive_ordinary_Gaussian_room_has_vanishing_measured_Maxwell_dual_and_Komar_mixed_rows_in_its_own_original_positive_exterior
