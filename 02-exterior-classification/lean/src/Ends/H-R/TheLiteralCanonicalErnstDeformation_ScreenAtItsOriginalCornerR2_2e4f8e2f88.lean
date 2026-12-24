import C30RSeatEndsTheSameSignedStationaryGeneratorOnEachPhysicalDoubleNormalPatchRetainsBothExplicitOldBoostLegsAndItsOwnOriginalSmoothAngularVelocityR2
import C30RSeatEndsTheEntirePhysicalErnstDeformationOnOneSignedNondegenerateMaterialRoomHasOneCommonTruePositiveDenominatorAndASmoothSignedMetricAcrossItsTwoNormalAxesR2
import C30RSeatEndsTheOneGenuineNormalPairAndItsOwnScreenInAnyMaterialDoubleNormalPatchKeepTheirExactCoframeRankOneDeformationAtTheSameSignedCornerR3
import C30RSeatEndsEachGenuinePositiveOrPartlyMissingRindlerPatchOfTheSameCountedOriginalMixedEndOwnsThreeSmoothSignedRepresentativesOfItsUnalteredADMPotentialsAcrossBothNormalAxesR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


theorem the_same_actual_wholly_or_partly_attained_double_normal_writer_has_a_smooth_unchanged_original_sharp_metric_for_every_parameter_and_its_exact_rank_one_corner_screen
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (Y:Ω×C→M)(κ η:ℝ)(ep:0<η)
 (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
   (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i):
 let θ:=A.θ
 let x:=c30rTod5LiftArmScreen (θ i)
 let P:=fun w:ℝ×Ω=>θ (F (w.1,θ.symm w.2))
 let v:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
 let β:=physicalSharpArmAxis
 let γ:=fun u w:Ω=>chartB A.g x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen w)
 ∃(O:Set E)(a b ψ:E→ℝ),IsOpen O ∧ x∈O ∧ O⊆A.O ∧
 (∀z∈O,0<z 0→0<z 1→mfderiv STModel STModel A.X z (v z)=H.T (A.X z) ∧
 a z=adm.electric (A.X z) ∧ b z=adm.magnetic (A.X z) ∧ ψ z=adm.twist (A.X z)) ∧
 let G:=fun (s:ℝ)(z:E)(k l:Ix4)=>actualSharpEightValue
       (originalSharpSpacetimeBookEight k l (writtenOriginalSignedSharpBook A.g v a b ψ (s,z)))
 (∀s∈Icc (0:ℝ) 1,∀z∈O,∀k l:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>G p.1 p.2 k l) (s,z) ∧
   (0<z 0→0<z 1→G s z k l=restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s) z k l)) ∧
 ∀s∈Icc (0:ℝ) 1,let p:=originalSharpSpacetimeBookEight 0 0 (writtenOriginalSignedSharpBook A.g v a b ψ (s,x))
 let l:=(1-s)/(1+s)
 let f:= -γ (β (v x)) (β (v x))
 let q:=1-l*f
 let u₀:=(1-f+(a x)^2+(b x)^2)/2
 let d:=(u₀+s*(1-u₀))^2+((s-1)*(ψ x)/2)^2
 let L:=(d/q)^(-(2/3):ℝ)*d
 let co:=l*(2-l*f)/q^2
 0<q ∧ 0<d ∧ 0<L ∧ ∀k j:Ix4,G s x k j=
 L*((eAxis k 0*eAxis j 1+eAxis k 1*eAxis j 0)/2+
    (γ (β (eAxis k)) (β (eAxis j))-co*γ (β (v x)) (β (eAxis k))*γ (β (v x)) (β (eAxis j)))):=by
 classical
 intro θ x P v β γ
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
 obtain ⟨O,oo,xo,ou,good⟩:=the_whole_parameter_deformation_of_every_smooth_physical_signed_field_book_is_jointly_regular_on_one_fixed_neighborhood_of_a_nonpositive_stationary_origin A.g v a b ψ U (o₁.inter o₂) x ⟨x₁,x₂⟩
    (fun k l=>(A.smooth k l).1.mono (fun z hz=>g₁ hz.1)) (vs.mono inter_subset_left)
    (sa.mono inter_subset_right) (sb.mono inter_subset_right) (sψ.mono inter_subset_right) ns
 have ooA:O⊆A.O:=fun z hz=>g₁ (ou hz).1
 have rd(z:E)(hz:z∈O)(z0:0<z 0)(z1:0<z 1):a z=adm.electric (A.X z) ∧ b z=adm.magnetic (A.X z) ∧ ψ z=adm.twist (A.X z):=by
   obtain ⟨join,proof⟩:=ar z (ou hz).2 z0 z1
   rw [join]
   exact proof
 refine ⟨O,a,b,ψ,oo,xo,ooA,(fun z hz z0 z1=>⟨tr z (ou hz).1 z0 z1,rd z hz z0 z1⟩),?_⟩
 intro G
 constructor
 · intro s hs z hz k l
   refine ⟨(good s hs z hz k l).2.2,?_⟩
   intro z0 z1
   have data: A.g z=restMassActualNativeSpacetimeTensorPull A.X H.g z:=(A.positive_room z (ooA hz) z0 z1).2.2.2.1
   obtain ⟨e,m,tw⟩:=rd z hz z0 z1
   have read:=the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame Qe A.X z (v z) (tr z (ou hz).1 z0 z1) s k l
   change actualSharpEightValue (originalSharpSpacetimeBookEight k l (originalSharpSpacetimeReadingBook s (A.g z) (v z) (a z) (b z) (ψ z)))=_
   rw [data,e,m,tw,qa,qb,qψ]
   exact read.2.symm
 · intro s hs p l f q u₀ d₀ L co
   have formula:=the_same_actual_nonpositive_corner_generator_in_its_native_normal_frame_gives_exactly_one_deformed_angular_screen_and_one_common_scale_on_the_normal_two_plane A.g x (v x) nv mv geom s (a x) (b x) (ψ x)
   have hf:p 1=f:=formula.1
   have hq:actualSharpEightQ p=q:=by change 1-l*p 1=1-l*f;rw [hf]
   have hd:actualSharpEightD p=d₀:=by
     change ((1-p 1+(a x)^2+(b x)^2)/2+s*(1-(1-p 1+(a x)^2+(b x)^2)/2))^2+((s-1)*(ψ x)/2)^2=_
     rw [hf]
   have pay:=good s hs x xo 0 0
   have qp:0<q:=by rw [←hq];exact pay.1
   have dp:0<d₀:=by rw [←hd];exact pay.2.1
   exact ⟨qp,dp,mul_pos (Real.rpow_pos_of_pos (div_pos dp qp) _) dp,formula.2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_wholly_or_partly_attained_double_normal_writer_has_a_smooth_unchanged_original_sharp_metric_for_every_parameter_and_its_exact_rank_one_corner_screen
