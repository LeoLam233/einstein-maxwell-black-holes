import C30RSeatEndsTheActualPositiveGravityOrdinaryEndHasItsOwnCountedRindlerClockBothPhysicalFieldsTheSharpCoframeOrdersAndTheSpacelikeLevelsAtAllOriginalTimesInTheSameMaterialExponentialR2
import C30RSeatEndsTheLocalNormalExponentialWritersOnOneActualPhysicalArmFormOneOriginalPositiveQuadrantAtlasAtEveryPairOfAngularLabelsOfItsSingleGlobalMaterialGaussianR4
import C30RSeatEndsTheRealPositiveQuadrantMapsIntoTheSameFourDimensionalSpacetimeAsAnImmersionWithItsOwnExactPhysicalPositiveKillingPeriodR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open TopologicalSpace Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_same_normalized_positive_gravity_ordinary_material_end_owns_a_complete_signed_Rindler_field_reader_on_each_original_angular_room_and_the_real_stationary_action_at_all_times
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀i:↥c.val,∃A:ActualNativeGaussianFermiWriter H J κ T i,
  (∀z∈A.O,(z 2,z 3)∈(chartAt Ω i).target) ∧
  (∀z∈A.O,0<z 0→0<z 1→∀s,J (κ*z 0*z 1/2) (Real.log (z 0)/κ+s,D.P.eval s ((chartAt Ω i).symm (z 2,z 3)))=
   H.flow.eval (orientedStationaryTime up s) (actualArmSpacetimeRead J κ i z)) ∧
  ∀z∈A.O,0<z 0→0<z 1→actualArmSpacetimeRead J κ i (gncActualFourQuadrantBoost (Real.exp (κ*T)) z)=
   H.flow.eval (orientedStationaryTime up T) (actualArmSpacetimeRead J κ i z):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J i
 let e:=chartAt Ω i
 let b:=e i
 let X:=fun z:ℝ×(ℝ×Ω)=>J z.1 (z.2.1,e.symm z.2.2)
 let L:=actualArmSpacetimeRead J κ i
 let p:=nativeArmOriginalCenter i
 let r:=fun z:E=>κ*z 0*z 1/2
 let v:=fun z:E=>Real.log (z 0)/κ
 let ang:=fun z:E=>(z 2,z 3)
 have kr(z:E):actualSingleNullCollarRead (gncActualLogQuadrant κ z)=(r z,v z,ang z):=by
   ext <;> simp [actualSingleNullCollarRead,gncActualLogQuadrant,r,v,ang,axisRead,eAxis]
 have identical:((X∘actualSingleNullCollarRead)∘gncActualLogQuadrant κ)=L:=by
   funext z;change X (actualSingleNullCollarRead (gncActualLogQuadrant κ z))=L z;rw [kr];rfl
 obtain ⟨W,wo,wi,wt,δ,dp,em,_,side⟩:=model.1 i
 obtain ⟨U,uc,G,F₀,sm,det,raw,_,mode,_⟩:=
   the_genuine_signed_arm_produces_its_two_axis_completion_with_the_entire_actual_positive_domain_read_when_the_source_has_its_original_inward_side H X κ T (orientedStationaryTime up T) δ W kp tp dp wo b wi em
 obtain ⟨η,ep,fl⟩:=model.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
 let O:Set E:=((U:Set E)∩r⁻¹' Ioo (-(min η δ)) (min η δ))∩ang⁻¹' W
 have ro:Continuous r:=by dsimp [r];fun_prop
 have ao:Continuous ang:=(axisRead 2).continuous.prodMk (axisRead 3).continuous
 have oo:IsOpen O:=(U.isOpen.inter (isOpen_Ioo.preimage ro)).inter (wo.preimage ao)
 have rp:r p=0:=by simp [r,p,nativeArmOriginalCenter,eAxis]
 have pp:ang p=b:=by ext <;> simp [ang,p,nativeArmOriginalCenter,b,e,eAxis]
 have po:p∈O:=⟨⟨uc,by change r p∈Ioo _ _;rw [rp];exact ⟨neg_lt_zero.mpr (lt_min ep dp),lt_min ep dp⟩⟩,by change ang p∈W;rw[pp];exact wi⟩
 have inU:O⊆U:=fun _ h=>h.1.1
 have dr(z:E)(hz:z∈O):r z∈Ioo (-δ) δ:=⟨(neg_le_neg (min_le_right η δ)).trans_lt hz.1.2.1,hz.1.2.2.trans_le (min_le_right _ _)⟩
 have er(z:E)(hz:z∈O):r z∈Ioo (-η) η:=⟨(neg_le_neg (min_le_left η δ)).trans_lt hz.1.2.1,hz.1.2.2.trans_le (min_le_left _ _)⟩
 have phys(z:E)(hz:z∈O)(za:0<z 0)(zb:0<z 1):
   PhysicalRegularAt L z ∧ L z∈H.outside ∧ G z=restMassActualNativeSpacetimeTensorPull L H.g z ∧
   F₀ z=restMassActualNativeSpacetimeTensorPull L H.F z ∧
   L (gncActualFourQuadrantBoost (Real.exp (κ*T)) z)=H.flow.eval (orientedStationaryTime up T) (L z):=by
   have inn:gncActualLogQuadrant κ z∈actualSingleNullCollarRead⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢW)):=by
     change actualSingleNullCollarRead (gncActualLogQuadrant κ z)∈(Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢW));rw [kr]
     exact ⟨dr z hz,mem_univ _,hz.2⟩
   have reg:=every_real_positive_quadrant_of_one_genuine_periodic_arm_has_its_own_physical_full_rank_map_and_its_literal_original_positive_Killing_return H X κ T (orientedStationaryTime up T) δ W kp.ne' em.1.2.2.2.1 z za inn
   have fields:=raw z (inU hz) za zb
   change (PhysicalRegularAt (((X∘actualSingleNullCollarRead)∘gncActualLogQuadrant κ)) z ∧ _) at reg
   rw [identical] at reg fields
   exact ⟨reg.1,fields.2.2 side,fields.1,fields.2.1,reg.2⟩
 obtain ⟨A,dom,_,_⟩:=each_actual_registered_smooth_Gaussian_wedge_writes_one_fixed_original_normal_exponential_chart_using_only_its_own_completed_metric_and_genuine_material_domain H J κ T i ⟨O,oo⟩ po G F₀
    (fun a b=>⟨(sm a b).1.mono inU,(sm a b).2.mono inU⟩) (fun z hz=>det z (inU hz)) (mode.mono inU)
    (by intro z hz za zb;let h:=phys z hz za zb;exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
 have live(z:E)(hz:z∈A.O):z∈O:=by rw[dom] at hz;exact hz
 exact ⟨A,(fun z hz=>wt (live z hz).2),(fun z hz _ _ s=>(fl (r z) (er z (live z hz)) (v z,e.symm (ang z))).2.1 s),
   fun z hz za zb=>(phys z (live z hz) za zb).2.2.2.2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_normalized_positive_gravity_ordinary_material_end_owns_a_complete_signed_Rindler_field_reader_on_each_original_angular_room_and_the_real_stationary_action_at_all_times
