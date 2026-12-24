import C30RTod6OnOneWholeCompactPositiveRindlerRectangleTheOrdinaryAndBothActualMixedRawFourChartsCoincideWithTheirOwnOriginalFullTimeProductAtEverySufficientlySmallScale

namespace EMClassification.C30RSeatEnds
open Set Filter Function ContinuousLinearMap Tod4 TopologicalSpace Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H


private theorem actualPositiveFiniteWriterIsDifferentiableOnEveryJointRankZoom6
 (X:E→M)(h:MetricField M)(μ ν κ ε:ℝ)(y:Ω)(z:E)
 (rank:IsUnit (c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ ε y z).det):
 MDifferentiableAt STModel STModel X (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z):=by
 let p:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 by_contra bad
 have zero:restMassActualNativeSpacetimeTensorPull X h p=0:=by
   funext i j
   change h (X p) (mfderiv STModel STModel X p (eAxis i)) (mfderiv STModel STModel X p (eAxis j))=0
   rw [mfderiv_zero_of_not_mdifferentiableAt bad];simp
 have full:c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ ε y z=0:=by
   unfold c30rTod6OriginalPhysicalPositiveZoom
   change _ • (_ * restMassActualNativeSpacetimeTensorPull X h p * _) = _
   rw [zero,Matrix.mul_zero,Matrix.zero_mul,smul_zero]
 exact rank.ne_zero (by rw [full];simp)

/-- Compactness in the moving angular centre and in the fixed physical comparison box is taken before the scale or either point is selected. -/
theorem c30rTod6_two_compact_families_inside_the_true_open_zero_slice_admit_one_product_neighborhood_and_one_common_positive_scale
 {A B:Type*}[TopologicalSpace A][TopologicalSpace B](C:Set A)(cc:IsCompact C)(K:Set B)(kc:IsCompact K)
 (T:Set ((A×B)×ℝ))(ot:IsOpen T)(at0:∀y∈C,∀z∈K,((y,z),(0:ℝ))∈T):
 ∃δ>0,∃U:Opens A,∃W:Opens B,C⊆U ∧ K⊆W ∧ ∀y∈U,∀z∈W,∀ε∈Ioc (0:ℝ) δ,((y,z),ε)∈T:=by
 have inc:(C×ˢK)×ˢ({0}:Set ℝ)⊆T:=by
   rintro ⟨⟨y,z⟩,t⟩ ⟨⟨hy,hz⟩,ht⟩
   have h:t=0:=Set.mem_singleton_iff.mp ht
   subst t;exact at0 y hy z hz
 obtain ⟨X,T₀,ox,ot₀,ck,one,tube⟩:=generalized_tube_lemma (cc.prod kc) (show IsCompact ({0}:Set ℝ) from isCompact_singleton) ot inc
 obtain ⟨U₀,W₀,ou,ow,cU,kW,uw⟩:=generalized_tube_lemma cc kc ox ck
 obtain ⟨r,rp,br⟩:=Metric.mem_nhds_iff.mp (ot₀.mem_nhds (one (Set.mem_singleton 0)))
 refine ⟨r/2,half_pos rp,⟨U₀,ou⟩,⟨W₀,ow⟩,cU,kW,?_⟩
 intro y hy z hz ε he
 apply tube
 refine ⟨uw (show (y,z)∈U₀×ˢW₀ from ⟨hy,hz⟩), br ?_⟩
 rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1]
 exact he.2.trans_lt (half_lt_self rp)

/-- Uniform material input room, including varying angular centres. Strict upper bounds are imposed at scale zero; true positivity of both normal parameters comes from the genuine positive radius at positive scale. -/
private theorem actualJointMaterialZeros6 (μ ν κ η l:ℝ)(ep:0<η)(D V₀:Set Ω)(dc:IsCompact D)(vo:IsOpen V₀)
 (dy:D⊆V₀)(O:Opens E)(seam:∀y∈D,c30rTod5LiftArmScreen y∈O)
 (K:Set E)(kc:IsCompact K)(pos:∀z∈K,0<axisRead 1 z):
 ∃δ>0,∃U:Opens Ω,∃W:Opens E,D⊆U ∧ K⊆W ∧ ∀y∈U,∀ε∈Ioc (0:ℝ) δ,∀z∈W,
 let t:=axisRead 0 z;let r:=c30rTod5FiniteZoomMaterialRadius ε z
 let f:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 f∈O ∧ c30rTod5FiniteZoomMaterialAngle y ε z∈V₀ ∧ r∈Ioo (0:ℝ) η ∧ l< -Real.log r ∧
 (κ/2)*r^2<η ∧ (r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η:=by
 let r:=fun q:(Ω×E)×ℝ=>q.2*axisRead 1 q.1.2
 let t:=fun q:(Ω×E)×ℝ=>axisRead 0 q.1.2
 let y:=fun q:(Ω×E)×ℝ=>q.1.1
 let z:=fun q:(Ω×E)×ℝ=>q.1.2
 let f:=fun q:(Ω×E)×ℝ=>c30rTod5LiftArmScreen (y q)+q.2 • actualTwoRatioRindlerShape μ ν κ (z q)
 let a:=fun q:(Ω×E)×ℝ=>y q+q.2 • (axisRead 2 (z q),axisRead 3 (z q))
 have ac(i:Ix4):Continuous (axisRead i):=(EuclideanSpace.proj i).continuous
 have yc:Continuous y:=continuous_fst.comp continuous_fst
 have zc:Continuous z:=continuous_snd.comp continuous_fst
 have liftc:Continuous c30rTod5LiftArmScreen:=(continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
 have rc:Continuous r:=continuous_snd.mul ((ac 1).comp zc)
 have tc:Continuous t:=(ac 0).comp zc
 have fc:Continuous f:=(liftc.comp yc).add (continuous_snd.smul
     ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.continuous.comp zc))
 have aa:Continuous a:=yc.add (continuous_snd.smul (((ac 2).comp zc).prodMk ((ac 3).comp zc)))
 let T:Set ((Ω×E)×ℝ):={q|f q∈O ∧ a q∈V₀ ∧ r q<Real.exp (-l) ∧ r q<η ∧
                (κ/2)*(r q)^2<η ∧ r q*Real.exp (κ*t q)<η ∧ r q*Real.exp (-(κ*t q))<η}
 have cp:Continuous (fun q:(Ω×E)×ℝ=>κ*t q):=continuous_const.mul tc
 have ot:IsOpen T:=(O.isOpen.preimage fc).inter ((vo.preimage aa).inter ((isOpen_lt rc continuous_const).inter
    ((isOpen_lt rc continuous_const).inter ((isOpen_lt (continuous_const.mul (rc.pow 2)) continuous_const).inter
    ((isOpen_lt (rc.mul (Real.continuous_exp.comp cp)) continuous_const).inter (isOpen_lt (rc.mul (Real.continuous_exp.comp cp.neg)) continuous_const))))))
 have at0:∀u∈D,∀v∈K,((u,v),(0:ℝ))∈T:=by
   intro u hu v _
   simp only [T,Set.mem_setOf_eq,f,a,r,y,z,zero_smul,add_zero,zero_mul,zero_pow (by decide : 2≠0),mul_zero]
   exact ⟨seam u hu,dy hu,Real.exp_pos _,ep,ep,ep,ep⟩
 obtain ⟨δ,dp,U,W₀,inU,inW,all⟩:=c30rTod6_two_compact_families_inside_the_true_open_zero_slice_admit_one_product_neighborhood_and_one_common_positive_scale D dc K kc T ot at0
 let W:Opens E:=⟨(W₀:Set E)∩(axisRead 1) ⁻¹' Ioi (0:ℝ),W₀.isOpen.inter (isOpen_Ioi.preimage (ac 1))⟩
 refine ⟨δ,dp,U,W,inU,fun z hz=>⟨inW hz,pos z hz⟩,?_⟩
 intro u hu ε he x hx t₀ r₀ f₀
 obtain ⟨zo,za,rl,re,rg,ra,rb⟩:=all u hu x hx.1 ε he
 have rp:0<r₀:=mul_pos he.1 hx.2
 have neg:Real.log r₀< -l:=(Real.log_lt_iff_lt_exp rp).mpr rl
 exact ⟨zo,za,⟨rp,re⟩,by linarith,rg,⟨⟨mul_pos rp (Real.exp_pos _),ra⟩,⟨mul_pos rp (Real.exp_pos _),rb⟩⟩⟩

/-- Exact events and their actual differential are available on a single full positive space-time room in the ordinary Gaussian member, in its signed original units. No tilted-slice velocity or point of M at the corner is an input. -/
theorem c30rTod6_all_centres_of_a_compact_original_ordinary_angular_patch_share_one_physical_four_box_and_one_positive_scale_for_the_identical_clock_and_tensor_writer
 [ChartedSpace Ω C] (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:OpenPartialHomeomorph Q (ℝ×C))(J:ℝ→ℝ×C→M)(P:StationaryFlow C)(κ σ l η:ℝ)
 (kp:0<κ)(ep:0<η)(ss:σ^2=1)
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (i:C)(D₀:Set Ω)(dc:IsCompact D₀)(dy:D₀⊆(chartAt Ω i).target)(K:Set E)(cc:IsCompact K)(pos:∀z∈K,0<axisRead 1 z):
 let μ:=Real.sqrt (κ/2);let X:=actualArmSpacetimeRead J κ i
 ∃e₀>0,∃U:Opens Ω,∃W:Opens E,D₀⊆U ∧ K⊆W ∧ ∀y∈U,∀ε∈Ioc (0:ℝ) e₀,∀z∈W,
 let t:=axisRead 0 z;let r:=c30rTod5FiniteZoomMaterialRadius ε z
 let m:=c30rTod5FiniteZoomMaterialAngle y ε z
 let f:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ μ⁻¹ κ z
 (N.product (σ*t,e.symm (-Real.log r,P.eval (-t) ((chartAt Ω i).symm m)))).val=X f ∧
 ∀s:ℝ,IsUnit (c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s) μ μ⁻¹ κ ε y z).det→MDifferentiableAt STModel STModel X f:=by
 intro μ X
 obtain ⟨e₀,dp,U,W,onθ,inside,all⟩:=actualJointMaterialZeros6 μ μ⁻¹ κ η l ep D₀ (chartAt Ω i).target dc (chartAt Ω i).open_target dy ⊤ (by intro y hy;trivial) K cc pos
 refine ⟨e₀,dp,U,W,onθ,inside,?_⟩
 intro y hy ε eps z wz t r m f
 obtain ⟨_,ay,rr,deep,g,_⟩:=all y hy ε eps z wz
 refine ⟨(c30rTod5_the_literal_ordinary_gaussian_zoom_reads_the_same_rebased_orbit_and_clock_at_every_point_of_its_actual_positive_window N e J P κ σ l η ε kp ss flight event i y z rr.1 deep g ay).symm,?_⟩
 intro s rank;exact actualPositiveFiniteWriterIsDifferentiableOnEveryJointRankZoom6 X (c30rGlobalSharpTensor Qe s) μ μ⁻¹ κ ε y z rank

/-- A true attained or missing-angle patch, with its own original marked angular carrier. Uniformity is joint in the bounded time, the positive radius and both angular coordinates, not merely along the centre meridian. -/
theorem c30rTod6_every_compact_set_of_true_mixed_receiving_angles_on_one_genuine_signed_patch_shares_the_same_physical_four_box_and_small_scale_for_its_marked_clock_and_tensor_writer
 {D:Type*}[TopologicalSpace D](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:OpenPartialHomeomorph Q (ℝ×C))(mark:C≃ₜD)(J:Ω×D→M)(κ η l:ℝ)(ep:0<η)(P:StationaryFlow C)
 (flight:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t w)))
 (event:∀s>l,∀w,(N.product (0,e.symm (s,w))).val=J ((Real.exp (-s),Real.exp (-s)),mark w))
 (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(D₀:Set Ω)(dc:IsCompact D₀)(dy:D₀⊆A.θ.target)(foot:∀y∈D₀,c30rTod5LiftArmScreen y∈A.O)(K:Set E)(cc:IsCompact K)(pos:∀z∈K,0<axisRead 1 z):
 let a:=mark.toOpenPartialHomeomorph.trans A.θ
 ∃e₀>0,∃U:Opens Ω,∃W:Opens E,D₀⊆U ∧ K⊆W ∧ ∀y∈U,∀ε∈Ioc (0:ℝ) e₀,∀z∈W,
 let t:=axisRead 0 z;let r:=c30rTod5FiniteZoomMaterialRadius ε z
 let m:=c30rTod5FiniteZoomMaterialAngle y ε z
 let f:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape 1 1 κ z
 (N.product (t,e.symm (-Real.log r,P.eval (-t) (a.symm m)))).val=A.X f ∧
 ∀s:ℝ,IsUnit (c30rTod6OriginalPhysicalPositiveZoom A.X (c30rGlobalSharpTensor Qe s) 1 1 κ ε y z).det→MDifferentiableAt STModel STModel A.X f:=by
 intro a
 obtain ⟨e₀,dp,U,W,onθ,inside,all⟩:=actualJointMaterialZeros6 1 1 κ η l ep D₀ A.θ.target dc A.θ.open_target dy A.O foot K cc pos
 refine ⟨e₀,dp,U,W,onθ,inside,?_⟩
 intro y hy ε eps z wz t r m f
 obtain ⟨inO,_,rr,deep,_,wedge⟩:=all y hy ε eps z wz
 refine ⟨(c30rTod5_the_literal_mixed_normal_zoom_reads_the_same_marked_orbit_and_clock_at_every_point_of_its_actual_positive_window N e mark J κ η l ε P flight event i A y z rr deep wedge inO).symm,?_⟩
 intro s rank;exact actualPositiveFiniteWriterIsDifferentiableOnEveryJointRankZoom6 A.X (c30rGlobalSharpTensor Qe s) 1 1 κ ε y z rank
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_all_centres_of_a_compact_original_ordinary_angular_patch_share_one_physical_four_box_and_one_positive_scale_for_the_identical_clock_and_tensor_writer
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_compact_set_of_true_mixed_receiving_angles_on_one_genuine_signed_patch_shares_the_same_physical_four_box_and_small_scale_for_its_marked_clock_and_tensor_writer
