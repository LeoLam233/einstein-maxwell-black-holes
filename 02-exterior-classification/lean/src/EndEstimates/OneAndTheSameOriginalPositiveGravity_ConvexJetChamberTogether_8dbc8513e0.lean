import C30RTod6EachActualPositiveGravityMarkOfTheOriginalClassifiedSystemHasOneGenuineCommonRegularLorentzRoomForTheWholeClosedPhysicalIntervalInBothItsTrueNullRulers
import C30RTod6ActualNativeConvexJetAndItsPDER3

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



open Tod3.SpinClifford
local notation "I₀" => Icc (0:ℝ) 1

private theorem scalarBack {X:Type*}[TopologicalSpace X]
 (U:Set X)(op:IsOpen U)(g:ℝ→X→ℝ)
 (joint:ContinuousOn (fun q:ℝ×X=>g (c30rTod6ClosedPhysicalClock q.1) q.2) (Prod.snd ⁻¹' U))
 (p:X)(pu:p∈U)(s:I₀):
 ContinuousAt (fun q:I₀×X=>g q.1.val q.2) (s,p):=by
 obtain ⟨_,_,co,rt⟩:=c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock
 let f:I₀×X→ℝ×X:=fun q=>(c30rTod6LiftAClosedPhysicalParameter q.1.val,q.2)
 have map:Continuous f:=(co.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
 have inside:f (s,p)∈Prod.snd ⁻¹' U:=pu
 have atp:=joint.continuousAt ((op.preimage continuous_snd).mem_nhds inside)
 have he:(fun q:I₀×X=>g q.1.val q.2)=(fun q:ℝ×X=>g (c30rTod6ClosedPhysicalClock q.1) q.2)∘f:=by
   funext q
   change g q.1.val q.2=g (c30rTod6ClosedPhysicalClock (c30rTod6LiftAClosedPhysicalParameter q.1.val)) q.2
   rw [rt q.1.val q.1.property]
 rw [he]
 exact atp.comp map.continuousAt

private theorem trueCanonicalRoom (G H:ℝ→Cov2)(U:Opens E)(p:E)(pu:p∈U)(p₀:p 0=0)(p₁:p 1=0)
 (joint:∀i j:Ix4,ContDiffOn ℝ ∞ (fun w:ℝ×E=>G (c30rTod6ClosedPhysicalClock w.1) w.2 i j) (Prod.snd ⁻¹' (U:Set E)))
 (sym:∀s∈I₀,∀z∈U,(G s z).transpose=G s z)(rev:∀s∈I₀,actualGraphFaceMetricPull (G s)=G s)
 (physical:∀s∈I₀,∀z∈U,0<z 0→0<z 1→G s z=H s z)
 (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(v:Ω)(L:ℝ→ℝ)
 (sy:∀a b:Ω,γ a b=γ b a)(po:∀a:Ω,a≠0→0<γ a a)
 (receipt:∀s∈I₀,c30rTod6PhysicalAxisReceipt (G s p) γ v ((1-s)/(1+s)) (L s))
 (μ ν:ℝ)(mp:0<μ)(np:0<ν):C30RTod6ClosedRegularWedge G H μ ν p U:=by
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let B:=fun s=>actualCoordinatePull F (G s)
 let Us:=F ⁻¹' (U:Set E)
 obtain ⟨op,here,smooth,transport⟩:=c30rTod6_the_same_original_sharp_family_transports_its_true_joint_closed_endpoint_coefficients_and_whole_signed_reflection_to_both_independent_regular_null_units_of_the_actual_positive_field
    U p pu p₀ p₁ G H joint rev physical μ ν
 let V₀:Opens E:=⟨Us,op⟩
 have continuous(s:I₀):ContinuousAt (fun q:I₀×E=>B q.1.val q.2) (s,p):=by
   apply continuousAt_pi.mpr
   intro i
   apply continuousAt_pi.mpr
   intro j
   exact scalarBack Us op (fun s z=>B s z i j) (smooth i j).continuousOn p here s
 have pair(s:ℝ)(ss:s∈I₀)(z:E)(hz:z∈V₀):(B s z).transpose=B s z:=by
   have id:B s=c30rTod6TrueScaledRegularPull μ ν (G s):=(transport s ss).2.1
   rw [id,c30rTod6_true_regular_pull_at_original_point]
   have ys : (G s (c30rTod6PhysicalNullRelabel μ ν z)).transpose = G s (c30rTod6PhysicalNullRelabel μ ν z) := sym s ss _ hz
   simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
   rw [ys]
 have ax(s:ℝ)(ss:s∈I₀):(B s p).det<0 ∧ B s p 0 0<0 ∧ ∀w:SpaceModel,w∈sphere 0 1→0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric (B s p)) w.ofLp:=by
   have id:B s=c30rTod6TrueScaledRegularPull μ ν (G s):=(transport s ss).2.1
   rw [id]
   exact c30rTod6_the_same_physical_axis_receipt_pays_a_strict_positive_whole_spatial_three_plane_and_both_actual_signs_for_arbitrary_positive_normal_rulers (G s) p p₀ p₁ μ ν mp np γ v _ _ (div_nonneg (sub_nonneg.mpr ss.2) (by linarith [ss.1])) sy po (receipt s ss)
 obtain ⟨O,point,sub,cof⟩:=c30rTod6_the_actual_regular_parameter_family_has_a_common_open_temporal_Lorentz_room_with_true_four_coframes_from_its_own_axis_values_and_its_actual_closed_parameter_continuity
    B V₀ p here continuous pair ax
 refine ⟨O,point,sub,fun i j=>(smooth i j).mono (fun _ hx=>sub hx),?_⟩
 intro s ss
 refine ⟨(transport s ss).1,?_⟩
 intro z hz
 obtain ⟨det,time,cov,sym,frame⟩:=cof s ss z hz
 exact ⟨det,time,cov,sym,frame,(transport s ss).2.2 z (sub hz)⟩

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem c30rTod6_a_single_original_ordinary_positive_gravity_writer_and_a_single_signed_sharp_metric_pay_both_the_temporal_open_room_and_full_native_pressure_at_every_physical_parameter_and_both_null_units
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
 (∀s∈I₀,actualGraphFaceMetricPull (originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s)))=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) ∧
 c30rTod6NativeFullCoefficientChamber (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) p U ∧
 ∀μ ν:ℝ,0<μ→0<ν→C30RTod6ClosedRegularWedge
  (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s)))
  (fun s=>restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s)) μ ν p U:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro K J i
 obtain ⟨A,W,U,point,sub,rev,joint,old,_⟩:=c30rTod6_each_ordinary_positive_gravity_mark_owns_the_same_genuinely_jointly_smooth_original_signed_deformation_family_on_its_actual_physical_neighborhood_through_both_closed_parameter_endpoints adm Qe qa qb qψ R c up T tp D ch u V N κ kp model i
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 let G₀:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G ((chartAt Ω i) i)
 let v₀:=physicalSharpArmAxis (W.vel p)
 let L:=fun s=>c30rTod6ActualAxisScale s γ v₀ (W.electric p) (W.magnetic p) (W.twist p)
 have p0:p 0=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 have p1:p 1=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 obtain ⟨_,_,_,_,_,_,sym₀⟩:=A.form
 have sy(a b:Ω):γ a b=γ b a:=by
   change chartB A.G p (c30rTod5LiftArmScreen a) (c30rTod5LiftArmScreen b)=chartB A.G p (c30rTod5LiftArmScreen b) (c30rTod5LiftArmScreen a)
   rw [chartB_eval,chartB_eval,Finset.sum_comm]
   congr 1;funext j;apply Finset.sum_congr rfl;intro k _
   rw [sym₀ p k j,mul_comm ((c30rTod5LiftArmScreen a) k) ((c30rTod5LiftArmScreen b) j)]
 have po:∀a:Ω,a≠0→0<γ a a:=(c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A).1
 have receipt(s:ℝ)(hs:s∈I₀):c30rTod6PhysicalAxisReceipt (G₀ s p) γ v₀ ((1-s)/(1+s)) (L s):=by
   have yes:G₀ s p=W.g s p:=(old s hs).2.2.2.2.1 p point (by rw [p0]) (by rw [p1])
   rw [yes]
   exact c30rTod6_actual_ordinary_regular_axis_coefficients Qe adm A W s hs
 refine ⟨A,W,U,point,sub,rev,fun s hs=>(old s hs).2.2.1,?_,?_⟩
 · have zero:actualGraphNormalRadius p=0:=by simp [p,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
   apply c30rTod6_the_signed_physical_chamber_supplies_the_genuine_PDE_its_own_uniform_open_convex_full_jet_room G₀ p p0 p1 U point
   · intro s hs
     exact ⟨(old s hs).1,(old s hs).2.1,fun z hz=>((old s hs).2.2.2.1 z hz).1⟩
   apply c30rTod6_actual_signed_chamber_margin_from_its_physical_center_and_joint_values G₀ p γ v₀ L sy po
   · intro s hs
     have both:=the_same_actual_ordinary_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter Qe adm A W 1 1 zero_lt_one zero_lt_one
     exact c30rTod6_actual_blended_metric_jointly_continuous_at_its_angular_axis W.g s p zero (fun j l=>(W.signed s hs p (sub point) j l).continuousAt) (both s hs).2.1
   · exact receipt
 intro μ ν mp np
 exact trueCanonicalRoom G₀ _ U p point p0 p1 joint
   (fun s hs z _=>(old s hs).2.1 z) (fun s hs=>(old s hs).2.2.1)
   (fun s hs=>(old s hs).2.2.2.2.2.1) γ v₀ L sy po receipt μ ν mp np

theorem c30rTod6_the_same_actual_mixed_return_gives_its_one_signed_physical_metric_both_the_temporal_open_room_and_native_positive_jet_room_at_all_physical_parameters_without_a_second_angular_chart
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
:
 let x:=c30rTod5LiftArmScreen (A.θ i)
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 (∀s∈I₀,actualGraphFaceMetricPull (originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s)))=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) ∧
 c30rTod6NativeFullCoefficientChamber (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))) x U ∧
 ∀μ ν:ℝ,0<μ→0<ν→C30RTod6ClosedRegularWedge
  (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s)))
  (fun s=>restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s)) μ ν x U:=by
 classical
 intro p
 obtain ⟨U,point,sub,rev,joint,old,_⟩:=c30rTod6_both_attained_and_missing_corner_mixed_positive_gravity_marks_own_the_same_genuinely_jointly_smooth_original_signed_deformation_family_on_their_actual_physical_neighborhood_through_both_closed_parameter_endpoints H G adm Qe κ T a d gt dp i A W ret
 let G₀:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s))
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 let v₀:=physicalSharpArmAxis (W.vel p)
 let L:=fun s=>c30rTod6ActualAxisScale s γ v₀ (W.electric p) (W.magnetic p) (W.twist p)
 have p0:p 0=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 have p1:p 1=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 have raw:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H G κ A
 have sy:∀a b:Ω,γ a b=γ b a:=raw.2.1 i A.center
 have po:∀a:Ω,a≠0→0<γ a a:=raw.2.2
 have receipt(s:ℝ)(hs:s∈I₀):c30rTod6PhysicalAxisReceipt (G₀ s p) γ v₀ ((1-s)/(1+s)) (L s):=by
   have yes:G₀ s p=W.g s p:=(old s hs).2.2.2.2.1 p point (by rw [p0]) (by rw [p1])
   rw [yes]
   exact c30rTod6_actual_mixed_regular_axis_coefficients Qe adm A W s hs
 refine ⟨U,point,sub,rev,fun s hs=>(old s hs).2.2.1,?_,?_⟩
 · have zero:actualGraphNormalRadius p=0:=by simp [p,actualGraphNormalRadius,c30rTod5LiftArmScreen,eAxis]
   apply c30rTod6_the_signed_physical_chamber_supplies_the_genuine_PDE_its_own_uniform_open_convex_full_jet_room G₀ p p0 p1 U point
   · intro s hs
     exact ⟨(old s hs).1,(old s hs).2.1,fun z hz=>((old s hs).2.2.2.1 z hz).1⟩
   apply c30rTod6_actual_signed_chamber_margin_from_its_physical_center_and_joint_values G₀ p γ v₀ L sy po
   · intro s hs
     have both:=the_same_actual_mixed_nondegenerate_corner_supplies_its_own_symmetric_opposite_fixed_axis_gram_with_negative_normal_difference_and_entire_positive_three_plane_for_every_original_parameter Qe adm A W 1 1 zero_lt_one zero_lt_one
     exact c30rTod6_actual_blended_metric_jointly_continuous_at_its_angular_axis W.g s p zero (fun j l=>(W.signed s hs p (sub point) j l).continuousAt) (both s hs).2.1
   · exact receipt
 intro μ ν mp np
 exact trueCanonicalRoom G₀ _ U p point p0 p1 joint
   (fun s hs z _=>(old s hs).2.1 z) (fun s hs=>(old s hs).2.2.1)
   (fun s hs=>(old s hs).2.2.2.2.2.1) γ v₀ L sy po receipt μ ν mp np

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_single_original_ordinary_positive_gravity_writer_and_a_single_signed_sharp_metric_pay_both_the_temporal_open_room_and_full_native_pressure_at_every_physical_parameter_and_both_null_units
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_actual_mixed_return_gives_its_one_signed_physical_metric_both_the_temporal_open_room_and_native_positive_jet_room_at_all_physical_parameters_without_a_second_angular_chart
