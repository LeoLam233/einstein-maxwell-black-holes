import C30RSeatEndsTheEntirePhysicalErnstDeformationOnOneSignedNondegenerateMaterialRoomHasOneCommonTruePositiveDenominatorAndASmoothSignedMetricAcrossItsTwoNormalAxesR2
import C30RSeatEndsTheOneGenuineNormalPairAndItsOwnScreenInAnyMaterialDoubleNormalPatchKeepTheirExactCoframeRankOneDeformationAtTheSameSignedCornerR3
import C30RSeatEndsTheFixedNormalExponentialOfEitherTrueMaterialArmCarriesTheThreeLiteralOriginalPotentialsAcrossItsOwnVirtualVertexInItsActualFermiCoordinatesR3
import C30RTod5TheActualContinuousCompletedArmHasItsOwnStrictPositiveScreenAtItsMissingVertexFromTheAdjacentPhysicalLorentzMetricR3
import C30RSeatEndsTheTrueCompleteAngularBodyMakesOneFiniteRindlerCoverWithOneActualWidthAndUniformCurvatureAndSharpTwoFieldOrdersForAllOfItsPresentAndOmittedCorners
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


theorem the_same_original_positive_gaussian_reader_keeps_the_actual_continuous_potential_triplet_of_its_signed_axis_in_the_canonical_deformation_with_its_own_physical_stationary_vector
 [ChartedSpace Ω C][IsManifold PC ∞ C]
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (J:ℝ→ℝ×C→M)(up:Bool)(κ T:ℝ)(kp:κ≠0)(P:ℝ×C→C)
 (ps:ContMDiff (RModel.prod PC) PC ∞ P)(id₀:∀y,P (0,y)=y)
 (i:C)(A:ActualNativeGaussianFermiWriter H J κ T i)
 (foot:∀z∈A.O,(z 2,z 3)∈(chartAt Ω i).target)
 (action:∀z∈A.O,0<z 0→0<z 1→∀s,J (κ*z 0*z 1/2) (Real.log (z 0)/κ+s,P (s,(chartAt Ω i).symm (z 2,z 3)))=
   H.flow.eval (orientedStationaryTime up s) (actualArmSpacetimeRead J κ i z)):
 let x:=nativeArmOriginalCenter i
 let X:=actualArmSpacetimeRead J κ i
 let B:=originalSignedAngularBoostInTheTrueMaterialPlane up κ P i
 let v:=genuineMaterialActionGenerator B
 let β:=physicalSharpArmAxis
 let γ:=fun u w:Ω=>chartB A.G x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen w)
 ∃(O:Set E)(a b ψ:E→ℝ),IsOpen O ∧ x∈O ∧ O⊆A.O ∧ ContinuousAt (fun z:E=>(a z,b z,ψ z)) x ∧
 (∀z∈O,0<z 0→0<z 1→mfderiv STModel STModel X z (v z)=H.T (X z) ∧
 a z=adm.electric (X z) ∧ b z=adm.magnetic (X z) ∧ ψ z=adm.twist (X z)) ∧
 let G:=fun (s:ℝ)(z:E)(k l:Ix4)=>actualSharpEightValue
       (originalSharpSpacetimeBookEight k l (writtenOriginalSignedSharpBook A.G v a b ψ (s,z)))
 (∀s∈Icc (0:ℝ) 1,∀z∈O,∀k l:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>G p.1 p.2 k l) (s,z) ∧
   (0<z 0→0<z 1→G s z k l=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z k l)) ∧
 ∀s∈Icc (0:ℝ) 1,let p:=originalSharpSpacetimeBookEight 0 0 (writtenOriginalSignedSharpBook A.G v a b ψ (s,x))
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
 intro x X B v β γ
 have x0:x 0=0:=by simp [x,nativeArmOriginalCenter,eAxis]
 have x1:x 1=0:=by simp [x,nativeArmOriginalCenter,eAxis]
 have boost(z:E)(hz:z∈A.O):=the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part H J up κ kp P ps id₀ i z (foot z hz)
 let V:Set E:=(A.O:Set E)∩{z:E|0<z 0∧0<z 1}
 obtain ⟨vs,phys⟩:=the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector H X B A.O V (fun z hz=>(boost z hz).1)
    inter_subset_left (fun z hz=>(A.raw z hz.1 hz.2.1 hz.2.2).1.1) (fun z hz=>(boost z hz.1).2.1)
    (fun z hz=>(boost z hz.1).2.2 hz.2.1 hz.2.2 (action z hz.1 hz.2.1 hz.2.2))
 have tr(z:E)(h:z∈A.O)(a:0<z 0)(b:0<z 1):mfderiv STModel STModel X z (v z)=H.T (X z):=phys z ⟨h,a,b⟩
 obtain ⟨O₂,_,a,b,ψ,o₂,x₂,_,_,_,sa,sb,sψ,ar,_⟩:=
  the_one_normal_exponential_writer_of_the_original_physical_arm_preserves_all_three_true_signed_potentials_at_its_possibly_virtual_center H adm J up κ T kp P ps id₀ i A A.O A.O.isOpen A.center action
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
 let U:=(A.O:Set E)∩O₂
 obtain ⟨O,oo,xo,ou,good⟩:=the_whole_parameter_deformation_of_every_smooth_physical_signed_field_book_is_jointly_regular_on_one_fixed_neighborhood_of_a_nonpositive_stationary_origin A.G v a b ψ U (A.O.isOpen.inter o₂) x ⟨A.center,x₂⟩
    (fun k l=>(A.differentiable k l).1.mono inter_subset_left) (vs.mono inter_subset_left)
    (sa.mono inter_subset_right) (sb.mono inter_subset_right) (sψ.mono inter_subset_right) ns
 have ooA:O⊆A.O:=fun z hz=>(ou hz).1
 have rd(z:E)(hz:z∈O)(z0:0<z 0)(z1:0<z 1):a z=adm.electric (X z) ∧ b z=adm.magnetic (X z) ∧ ψ z=adm.twist (X z):=ar z (ou hz).2 z0 z1
 have cpot:ContinuousAt (fun z:E=>(a z,b z,ψ z)) x:=((sa.contDiffAt (o₂.mem_nhds x₂)).continuousAt).prodMk (((sb.contDiffAt (o₂.mem_nhds x₂)).continuousAt).prodMk ((sψ.contDiffAt (o₂.mem_nhds x₂)).continuousAt))
 refine ⟨O,a,b,ψ,oo,xo,ooA,cpot,(fun z hz z0 z1=>⟨tr z (ooA hz) z0 z1,rd z hz z0 z1⟩),?_⟩
 intro G
 constructor
 · intro s hs z hz k l
   refine ⟨(good s hs z hz k l).2.2,?_⟩
   intro z0 z1
   have data: A.G z=restMassActualNativeSpacetimeTensorPull X H.g z:=(A.raw z (ooA hz) z0 z1).2.2.1
   obtain ⟨e,m,tw⟩:=rd z hz z0 z1
   have read:=the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame Qe X z (v z) (tr z (ooA hz) z0 z1) s k l
   change actualSharpEightValue (originalSharpSpacetimeBookEight k l (originalSharpSpacetimeReadingBook s (A.G z) (v z) (a z) (b z) (ψ z)))=_
   rw [data,e,m,tw,qa,qb,qψ]
   exact read.2.symm
 · intro s hs p l f q u₀ d₀ L co
   have formula:=the_same_actual_nonpositive_corner_generator_in_its_native_normal_frame_gives_exactly_one_deformed_angular_screen_and_one_common_scale_on_the_normal_two_plane A.G x (v x) n0 n1 geom s (a x) (b x) (ψ x)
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
#print axioms EMClassification.C30RSeatEnds.the_same_original_positive_gaussian_reader_keeps_the_actual_continuous_potential_triplet_of_its_signed_axis_in_the_canonical_deformation_with_its_own_physical_stationary_vector
