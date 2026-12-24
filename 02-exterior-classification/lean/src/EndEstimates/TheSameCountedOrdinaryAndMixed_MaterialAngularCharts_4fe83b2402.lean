import C30RTod6TheActualNormalizedErnstCubeRootIsUniformlyPositiveAndBoundedOnAllParametersNearATrueFinitePhysicalAngularFace
import C30RSeatEndsTheLiteralCanonicalErnstDeformationOfEachActuallyCountedFullOrPartialMixedEndAlreadyHasItsJointSmoothSignedMetricAndExactReducedNormalScreenAtItsOriginalCornerR2
import C30RSeatEndsTheVerySameTruePositiveOrdinaryGaussianKeepsItsThreeContinuousSignedPotentialTracesWithTheGenuineStationaryVectorAndTheUnchangedCanonicalTensor
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Book" => (OriginalSharpSpacetimeReadingIndex→ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

def c30rTod6OriginalComparisonBaseFactorMeasuredOnItsActualPositiveMaterialRoom
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)(x:E)(U:Set E):Prop:=
 ∃r>0,∃c>0,∃b>0,ball x r⊆U ∧ ∀z∈ball x r,0<z 0→0<z 1→∀s∈Icc (0:ℝ) 1,
 c≤(c30rGlobalL Q s (X z))^(1/3:ℝ) ∧ (c30rGlobalL Q s (X z))^(1/3:ℝ)≤b ∧ 0<c30rGlobalL Q s (X z)

private theorem tod6_from_signed_actual_original_fields_to_its_all_parameter_conformal_cost
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)(x:E)(U:Set E)(ou:IsOpen U)(xu:x∈U)
 (g:Cov2)(v:E→E)(a b ψ:E→ℝ)(gs:∀i j:Ix4,ContinuousAt (fun z=>g z i j) x)(vs:ContinuousAt v x)
 (t:ContinuousAt (fun z=>(a z,b z,ψ z)) x)(ns:-(chartB g x (v x) (v x))≤0)
 (phys:∀z∈U,0<z 0→0<z 1→g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧
 mfderiv STModel STModel X z (v z)=H.T (X z) ∧ a z=Q.a (X z) ∧ b z=Q.b (X z) ∧ ψ z=Q.ψ (X z)):
 c30rTod6OriginalComparisonBaseFactorMeasuredOnItsActualPositiveMaterialRoom Q X x U:=by
 let B:=fun z:E=>originalSharpSpacetimeReadingBook 0 (g z) (v z) (a z) (b z) (ψ z)
 have cb:ContinuousAt B x:=by
   apply continuousAt_pi.mpr
   intro k
   rcases k with _|k
   · exact continuousAt_const
   rcases k with ij|k
   · exact gs ij.1 ij.2
   rcases k with i|i
   · exact (axisRead i).continuous.continuousAt.comp vs
   · fin_cases i <;> first | exact t.fst | exact t.snd.fst | exact t.snd.snd
 let R:=fun z:E=>(originalSharpSpacetimeBookStationaryNorm (B z),a z,b z,ψ z)
 have rc:ContinuousAt R x:=((the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots 0 0).1.continuous.continuousAt.comp cb).prodMk t
 have n0:(R x).1≤0:=(((the_true_field_book_stationary_square_of_any_limiting_matrix_is_its_actual_bilinear_value_on_the_same_written_velocity 0 g x (v x) (a x) (b x) (ψ x)).trans_le ns):_)
 apply c30rTod6_the_original_positive_finite_material_face_has_one_true_Ernst_factor_cap_for_the_actual_base_unit_normal_through_the_whole_canonical_interval Q X x U ou xu R rc n0
 intro z hz za zb
 obtain ⟨raw,vel,el,ma,tw⟩:=phys z hz za zb
 change (originalSharpSpacetimeBookStationaryNorm (originalSharpSpacetimeReadingBook 0 (g z) (v z) (a z) (b z) (ψ z)),a z,b z,ψ z)=_
 rw [raw,el,ma,tw]
 exact Prod.ext (the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame Q X z (v z) vel 0 0 0).1 rfl

theorem c30rTod6_the_original_wholly_or_partly_attained_positive_end_pays_the_true_physical_base_normal_scale_on_its_own_material_room
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (Y:Ω×C→M)(κ η:ℝ)(ep:0<η)
 (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
   (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i):
 c30rTod6OriginalComparisonBaseFactorMeasuredOnItsActualPositiveMaterialRoom Qe A.X (c30rTod5LiftArmScreen (A.θ i)) A.O:=by
 classical
 let θ:=A.θ
 let x:=c30rTod5LiftArmScreen (θ i)
 let P:=fun w:ℝ×Ω=>θ (F (w.1,θ.symm w.2))
 let v:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
 let β:=physicalSharpArmAxis
 let γ:=fun u w:Ω=>chartB A.g x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen w)
 obtain ⟨O₁,o₁,x₁,g₁,sm,vs,tr⟩:=the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative H Y κ η ep F fc id₀ act i A
 obtain ⟨O₂,a,b,ψ,o₂,x₂,g₂,sa,sb,sψ,ar⟩:=each_true_original_two_normal_end_room_extends_its_three_literal_ADM_potentials_in_its_actual_angle_and_across_both_axes_even_if_its_original_vertex_is_not_a_spacetime_event H adm Y κ η ep F fc id₀ act i A
 have x0:x 0=0:=by simp [x,c30rTod5LiftArmScreen,eAxis]
 have x1:x 1=0:=by simp [x,c30rTod5LiftArmScreen,eAxis]
 obtain ⟨nv,mv⟩:=the_two_normal_components_of_that_same_signed_stationary_generator_vanish_at_its_original_corner κ P x x0 x1 (sm x x₁)
 have geom:(∀u w:E,chartB A.g x u w=(u 0*w 1+u 1*w 0)/2+γ (β u) (β w)):=A.true_block.1
 have same:chartB A.g x (v x) (v x)=γ (β (v x)) (β (v x)):=by
   have tmp:=geom (v x) (v x)
   change v x 0=0 at nv
   change v x 1=0 at mv
   simpa only [nv,mv,zero_mul,add_zero,zero_div,zero_add] using tmp
 have ns:-(chartB A.g x (v x) (v x))≤0:=by
   rw [same,neg_nonpos]
   by_cases eq:β (v x)=0
   · rw [eq];simp [γ,c30rTod5LiftArmScreen,chartB]
   · exact (A.true_block.2 (β (v x)) eq).le
 let U:=O₁∩O₂
 have xu:x∈U:=⟨x₁,x₂⟩
 have gs(k l:Ix4):ContinuousAt (fun z=>A.g z k l) x:=((A.smooth k l).1.contDiffAt (A.O.isOpen.mem_nhds (g₁ x₁))).continuousAt
 have vp:ContinuousAt v x:=(vs.contDiffAt (o₁.mem_nhds x₁)).continuousAt
 have tp:ContinuousAt (fun z:E=>(a z,b z,ψ z)) x:=((sa.contDiffAt (o₂.mem_nhds x₂)).continuousAt).prodMk (((sb.contDiffAt (o₂.mem_nhds x₂)).continuousAt).prodMk ((sψ.contDiffAt (o₂.mem_nhds x₂)).continuousAt))
 have ph(z:E)(hz:z∈U)(za:0<z 0)(zb:0<z 1): A.g z=restMassActualNativeSpacetimeTensorPull A.X H.g z ∧ mfderiv STModel STModel A.X z (v z)=H.T (A.X z) ∧ a z=Qe.a (A.X z) ∧ b z=Qe.b (A.X z) ∧ ψ z=Qe.ψ (A.X z):=by
   obtain ⟨join,h⟩:=ar z hz.2 za zb
   have data:a z=adm.electric (A.X z) ∧ b z=adm.magnetic (A.X z) ∧ ψ z=adm.twist (A.X z):=by rw [join];exact h
   rw [←qa,←qb,←qψ]
   exact ⟨(A.positive_room z (g₁ hz.1) za zb).2.2.2.1,tr z hz.1 za zb,data⟩
 obtain ⟨r,rp,c,cp,b₀,bp,hu,prop⟩:=tod6_from_signed_actual_original_fields_to_its_all_parameter_conformal_cost Qe A.X x U (o₁.inter o₂) xu A.g v a b ψ gs vp tp ns ph
 exact ⟨r,rp,c,cp,b₀,bp,fun z hz=>g₁ (hu hz).1,prop⟩

theorem c30rTod6_the_original_ordinary_positive_gaussian_in_either_time_orientation_pays_the_actual_comparison_base_lapse_scale_on_its_own_physical_arm
 [ChartedSpace Ω C][IsManifold PC ∞ C]
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (J:ℝ→ℝ×C→M)(up:Bool)(κ T:ℝ)(kp:κ≠0)(P:ℝ×C→C)
 (ps:ContMDiff (RModel.prod PC) PC ∞ P)(id₀:∀y,P (0,y)=y)
 (i:C)(A:ActualNativeGaussianFermiWriter H J κ T i)
 (foot:∀z∈A.O,(z 2,z 3)∈(chartAt Ω i).target)
 (action:∀z∈A.O,0<z 0→0<z 1→∀s,J (κ*z 0*z 1/2) (Real.log (z 0)/κ+s,P (s,(chartAt Ω i).symm (z 2,z 3)))=
   H.flow.eval (orientedStationaryTime up s) (actualArmSpacetimeRead J κ i z)):
 c30rTod6OriginalComparisonBaseFactorMeasuredOnItsActualPositiveMaterialRoom Qe (actualArmSpacetimeRead J κ i) (nativeArmOriginalCenter i) A.O:=by
 classical
 let x:=nativeArmOriginalCenter i
 let X:=actualArmSpacetimeRead J κ i
 let B:=originalSignedAngularBoostInTheTrueMaterialPlane up κ P i
 let v:=genuineMaterialActionGenerator B
 let β:=physicalSharpArmAxis
 let γ:=fun u w:Ω=>chartB A.G x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen w)
 have x0:x 0=0:=by simp [x,nativeArmOriginalCenter,eAxis]
 have x1:x 1=0:=by simp [x,nativeArmOriginalCenter,eAxis]
 have boost(z:E)(hz:z∈A.O):=the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part H J up κ kp P ps id₀ i z (foot z hz)
 let V:Set E:=(A.O:Set E)∩{z:E|0<z 0∧0<z 1}
 obtain ⟨vs,phys⟩:=the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector H X B A.O V (fun z hz=>(boost z hz).1)
    inter_subset_left (fun z hz=>(A.raw z hz.1 hz.2.1 hz.2.2).1.1) (fun z hz=>(boost z hz.1).2.1)
    (fun z hz=>(boost z hz.1).2.2 hz.2.1 hz.2.2 (action z hz.1 hz.2.1 hz.2.2))
 have tr(z:E)(h:z∈A.O)(a:0<z 0)(b:0<z 1):mfderiv STModel STModel X z (v z)=H.T (X z):=phys z ⟨h,a,b⟩
 have nv:v x 0=0 ∧ v x 1=0:=by
   let path:ℝ→ℝ×E:=fun t=>(t,x)
   have path' : HasDerivAt path ((1,0):ℝ×E) 0:=(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
   have db:HasDerivAt (B ∘ path) (v x) 0:=((boost x A.center).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 path'
   have zero(k:Ix4)(eq:((axisRead k)∘B∘path)=fun _ : ℝ=>0):v x k=0:=by
     have d:= (axisRead k).hasFDerivAt.comp_hasDerivAt 0 db
     change HasDerivAt ((axisRead k)∘B∘path) (v x k) 0 at d
     rw [eq] at d
     exact d.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
   constructor
   · apply zero 0;funext t;simp [B,path,originalSignedAngularBoostInTheTrueMaterialPlane,nativeArmNormalCoord,axisRead,eAxis,x0]
   · apply zero 1;funext t;simp [B,path,originalSignedAngularBoostInTheTrueMaterialPlane,nativeArmNormalCoord,axisRead,eAxis,x1]
 obtain ⟨n0,n1⟩:=nv
 obtain ⟨positive,normal⟩:=c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A
 have geom:(∀u w:E,chartB A.G x u w=(u 0*w 1+u 1*w 0)/2+γ (β u) (β w)):=normal
 have same:chartB A.G x (v x) (v x)=γ (β (v x)) (β (v x)):=by
   simpa only [n0,n1,zero_mul,add_zero,zero_div,zero_add] using geom (v x) (v x)
 have ns:-(chartB A.G x (v x) (v x))≤0:=by
   rw [same,neg_nonpos]
   by_cases h:β (v x)=0
   · rw [h]
     change 0≤chartB A.G x (c30rTod5LiftArmScreen (0:Ω)) (c30rTod5LiftArmScreen (0:Ω))
     rw [show c30rTod5LiftArmScreen (0:Ω)=0 by simp [c30rTod5LiftArmScreen],map_zero]
   · exact (positive _ h).le
 obtain ⟨O,a,b,ψ,op,xo,sub,cont,real,_⟩:=the_same_original_positive_gaussian_reader_keeps_the_actual_continuous_potential_triplet_of_its_signed_axis_in_the_canonical_deformation_with_its_own_physical_stationary_vector H adm Qe qa qb qψ J up κ T kp P ps id₀ i A foot action
 have gs(k l:Ix4):ContinuousAt (fun z=>A.G z k l) x:=((A.differentiable k l).1.contDiffAt (A.O.isOpen.mem_nhds A.center)).continuousAt
 have vp:ContinuousAt v x:=(vs.contDiffAt (A.O.isOpen.mem_nhds A.center)).continuousAt
 have ph(z:E)(hz:z∈O)(za:0<z 0)(zb:0<z 1): A.G z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ mfderiv STModel STModel X z (v z)=H.T (X z) ∧ a z=Qe.a (X z) ∧ b z=Qe.b (X z) ∧ ψ z=Qe.ψ (X z):=by
   rw [←qa,←qb,←qψ]
   exact ⟨(A.raw z (sub hz) za zb).2.2.1,real z hz za zb⟩
 obtain ⟨r,rp,c,cp,b₀,bp,hu,prop⟩:=tod6_from_signed_actual_original_fields_to_its_all_parameter_conformal_cost Qe X x O op xo A.G v a b ψ gs vp cont ns ph
 exact ⟨r,rp,c,cp,b₀,bp,hu.trans sub,prop⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_wholly_or_partly_attained_positive_end_pays_the_true_physical_base_normal_scale_on_its_own_material_room
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_ordinary_positive_gaussian_in_either_time_orientation_pays_the_actual_comparison_base_lapse_scale_on_its_own_physical_arm
