import C30RTod6TheSameSolvedPositiveFillingObeysItsFullMaximalEquationInTheActualNormalizedRindlerFourMetricOfItsOwnReconstructedCorotatingRoof
import C30RTod5TheSameTrueOrdinaryOrMixedFiniteZoomReadsTheExactOriginalCorotatingProductAtEachActualWrittenPoint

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


private theorem actualPositiveFiniteWriterIsDifferentiableOnEveryFullRankRealZoom6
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

/-- A compact set of genuine positive radii at bounded material times admits one open space-time room before the small scale is chosen. All two null-square, Gaussian, angular and logarithmic membership tests are actual inequalities; only the limiting zero-angle foot is used to choose an open set. -/
private theorem actualFiniteWholeCompactInputRoom6
 (μ ν κ η l:ℝ)(ep:0<η)(y:Ω)(V₀:Set Ω)(vo:IsOpen V₀)(yt:y∈V₀)
 (O:Opens E)(zp:c30rTod5LiftArmScreen y∈O)(K:Set E)(cc:IsCompact K)(pos:∀z∈K,0<axisRead 1 z):
 ∃e₀>0,∃W:Opens E,K⊆W ∧ ∀ε∈Ioc (0:ℝ) e₀,∀z∈W,
 let t:=axisRead 0 z;let r:=c30rTod5FiniteZoomMaterialRadius ε z
 let f:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 f∈O ∧ c30rTod5FiniteZoomMaterialAngle y ε z∈V₀ ∧ r∈Ioo (0:ℝ) η ∧ l< -Real.log r ∧
 (κ/2)*r^2<η ∧ (r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η:=by
 let r:=fun q:E×ℝ=>q.2*axisRead 1 q.1
 let t:=fun q:E×ℝ=>axisRead 0 q.1
 let f:=fun q:E×ℝ=>c30rTod5LiftArmScreen y+q.2 • actualTwoRatioRindlerShape μ ν κ q.1
 let a:=fun q:E×ℝ=>y+q.2 • (axisRead 2 q.1,axisRead 3 q.1)
 have ac(i:Ix4):Continuous (axisRead i):=(EuclideanSpace.proj i).continuous
 have rc:Continuous r:=continuous_snd.mul ((ac 1).comp continuous_fst)
 have tc:Continuous t:=(ac 0).comp continuous_fst
 have fc:Continuous f:=continuous_const.add (continuous_snd.smul
     ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.continuous.comp continuous_fst))
 have aa:Continuous a:=continuous_const.add (continuous_snd.smul (((ac 2).comp continuous_fst).prodMk ((ac 3).comp continuous_fst)))
 let T:Set (E×ℝ):={q|f q∈O ∧ a q∈V₀ ∧ r q<Real.exp (-l) ∧ r q<η ∧
                (κ/2)*(r q)^2<η ∧ r q*Real.exp (κ*t q)<η ∧ r q*Real.exp (-(κ*t q))<η}
 have cp:Continuous (fun q:E×ℝ=>κ*t q):=continuous_const.mul tc
 have ot:IsOpen T:=(O.isOpen.preimage fc).inter ((vo.preimage aa).inter ((isOpen_lt rc continuous_const).inter
    ((isOpen_lt rc continuous_const).inter ((isOpen_lt (continuous_const.mul (rc.pow 2)) continuous_const).inter
    ((isOpen_lt (rc.mul (Real.continuous_exp.comp cp)) continuous_const).inter (isOpen_lt (rc.mul (Real.continuous_exp.comp cp.neg)) continuous_const))))))
 have at0:K×ˢ({0}:Set ℝ)⊆T:=by
   rintro ⟨z,b⟩ ⟨_,hb⟩
   have bz:b=0:=Set.mem_singleton_iff.mp hb;subst b
   simp only [T,Set.mem_setOf_eq,f,a,r,zero_smul,add_zero,zero_mul,zero_pow (by decide : 2≠0),mul_zero]
   exact ⟨zp,yt,Real.exp_pos _,ep,ep,ep,ep⟩
 obtain ⟨W₀,scaleRoom,ow,ov,win,one,tube⟩:=generalized_tube_lemma cc (show IsCompact ({0}:Set ℝ) from isCompact_singleton) ot at0
 obtain ⟨δ,dp,ballIn⟩:=Metric.mem_nhds_iff.mp (ov.mem_nhds (one (Set.mem_singleton 0)))
 let W:Opens E:=⟨W₀∩(axisRead 1) ⁻¹' Ioi (0:ℝ),ow.inter (isOpen_Ioi.preimage (ac 1))⟩
 refine ⟨δ/2,half_pos dp,W,fun z hz=>⟨win hz,pos z hz⟩,?_⟩
 intro ε he z wz t₀ r₀ f₀
 have ev:ε∈scaleRoom:=ballIn (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1];exact he.2.trans_lt (half_lt_self dp))
 obtain ⟨zo,za,rl,re,rg,ra,rb⟩:=tube (show (z,ε)∈W₀×ˢscaleRoom from ⟨wz.1,ev⟩)
 have rp:0<r₀:=mul_pos he.1 wz.2
 have neg:Real.log r₀< -l:=(Real.log_lt_iff_lt_exp rp).mpr rl
 exact ⟨zo,za,⟨rp,re⟩,by linarith,rg,
   ⟨⟨mul_pos rp (Real.exp_pos _),ra⟩,⟨mul_pos rp (Real.exp_pos _),rb⟩⟩⟩

/-- Exact events and their actual differential are available on a single full positive space-time room in the ordinary Gaussian member, in its signed original units. No tilted-slice velocity or point of M at the corner is an input. -/
theorem c30rTod6_every_compact_positive_spacetime_window_of_the_same_ordinary_finite_end_reads_its_true_entire_corotating_original_product_for_all_small_scales
 [ChartedSpace Ω C] (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:OpenPartialHomeomorph Q (ℝ×C))(J:ℝ→ℝ×C→M)(P:StationaryFlow C)(κ σ l η:ℝ)
 (kp:0<κ)(ep:0<η)(ss:σ^2=1)
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (i:C)(y:Ω)(yt:y∈(chartAt Ω i).target)(K:Set E)(cc:IsCompact K)(pos:∀z∈K,0<axisRead 1 z):
 let μ:=Real.sqrt (κ/2);let X:=actualArmSpacetimeRead J κ i
 ∃e₀>0,∃W:Opens E,K⊆W ∧ ∀ε∈Ioc (0:ℝ) e₀,∀z∈W,
 let t:=axisRead 0 z;let r:=c30rTod5FiniteZoomMaterialRadius ε z
 let m:=c30rTod5FiniteZoomMaterialAngle y ε z
 let f:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ μ⁻¹ κ z
 (N.product (σ*t,e.symm (-Real.log r,P.eval (-t) ((chartAt Ω i).symm m)))).val=X f ∧
 ∀s:ℝ,IsUnit (c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s) μ μ⁻¹ κ ε y z).det→MDifferentiableAt STModel STModel X f:=by
 intro μ X
 obtain ⟨e₀,dp,W,inside,all⟩:=actualFiniteWholeCompactInputRoom6 μ μ⁻¹ κ η l ep y (chartAt Ω i).target (chartAt Ω i).open_target yt ⊤ (by trivial) K cc pos
 refine ⟨e₀,dp,W,inside,?_⟩
 intro ε eps z wz t r m f
 obtain ⟨_,ay,rr,deep,g,_⟩:=all ε eps z wz
 refine ⟨(c30rTod5_the_literal_ordinary_gaussian_zoom_reads_the_same_rebased_orbit_and_clock_at_every_point_of_its_actual_positive_window N e J P κ σ l η ε kp ss flight event i y z rr.1 deep g ay).symm,?_⟩
 intro s rank;exact actualPositiveFiniteWriterIsDifferentiableOnEveryFullRankRealZoom6 X (c30rGlobalSharpTensor Qe s) μ μ⁻¹ κ ε y z rank

/-- A true attained or missing-angle patch, with its own original marked angular carrier. Uniformity is joint in the bounded time, the positive radius and both angular coordinates, not merely along the centre meridian. -/
theorem c30rTod6_every_compact_positive_spacetime_window_of_either_true_mixed_finite_end_reads_its_same_entire_marked_original_product_for_all_small_scales
 {D:Type*}[TopologicalSpace D](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:OpenPartialHomeomorph Q (ℝ×C))(mark:C≃ₜD)(J:Ω×D→M)(κ η l:ℝ)(ep:0<η)(P:StationaryFlow C)
 (flight:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t w)))
 (event:∀s>l,∀w,(N.product (0,e.symm (s,w))).val=J ((Real.exp (-s),Real.exp (-s)),mark w))
 (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(u:D)(onU:u∈A.near)(K:Set E)(cc:IsCompact K)(pos:∀z∈K,0<axisRead 1 z):
 let a:=mark.toOpenPartialHomeomorph.trans A.θ
 let y:=A.θ u
 ∃e₀>0,∃W:Opens E,K⊆W ∧ ∀ε∈Ioc (0:ℝ) e₀,∀z∈W,
 let t:=axisRead 0 z;let r:=c30rTod5FiniteZoomMaterialRadius ε z
 let m:=c30rTod5FiniteZoomMaterialAngle y ε z
 let f:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape 1 1 κ z
 (N.product (t,e.symm (-Real.log r,P.eval (-t) (a.symm m)))).val=A.X f ∧
 ∀s:ℝ,IsUnit (c30rTod6OriginalPhysicalPositiveZoom A.X (c30rGlobalSharpTensor Qe s) 1 1 κ ε y z).det→MDifferentiableAt STModel STModel A.X f:=by
 intro a y
 obtain ⟨e₀,dp,W,inside,all⟩:=actualFiniteWholeCompactInputRoom6 1 1 κ η l ep y A.θ.target A.θ.open_target (A.θ.map_source (A.use onU)) A.O (A.in_chart (A.foot u onU)) K cc pos
 refine ⟨e₀,dp,W,inside,?_⟩
 intro ε eps z wz t r m f
 obtain ⟨inO,_,rr,deep,_,wedge⟩:=all ε eps z wz
 refine ⟨(c30rTod5_the_literal_mixed_normal_zoom_reads_the_same_marked_orbit_and_clock_at_every_point_of_its_actual_positive_window N e mark J κ η l ε P flight event i A y z rr deep wedge inO).symm,?_⟩
 intro s rank;exact actualPositiveFiniteWriterIsDifferentiableOnEveryFullRankRealZoom6 A.X (c30rGlobalSharpTensor Qe s) 1 1 κ ε y z rank
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_compact_positive_spacetime_window_of_the_same_ordinary_finite_end_reads_its_true_entire_corotating_original_product_for_all_small_scales
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_compact_positive_spacetime_window_of_either_true_mixed_finite_end_reads_its_same_entire_marked_original_product_for_all_small_scales
