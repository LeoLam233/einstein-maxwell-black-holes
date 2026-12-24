import C30RTod6OneActualBufferedReflectedFamilyOfPositiveGravityLimitGraphsHasOneHolderExponentAndPriceForEveryTrueFirstJetAcrossTheEntireSameRegularRimBall
import C30RTod6TheActualTwoNullAxesAndTheThreeReflectedPhysicalFirstSlopesGiveTheSignedRimItsUniformBaseLapseWithoutSupplyingARadialFootOrAnOperatorNorm

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Topology TopologicalSpace Matrix ClassificationInput Tod4 Tod3.SpinWeak Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)}

/-- A *read* of an already extracted original observer on the measured
punctured half-graph. The selected physical event, three slopes, parameter
and actual pulled metric must agree at that very cut. There is no value or
estimate of a lapse, reflected normal, or derivative modulus in these data. -/
structure C30RTod6ComparisonObserverOnItsActualPositiveHalf
 {Q:ActualNormalizedErnstPotentials H}{G:ℝ→Cov2}{U:Set (ℝ×E)}{z:V}{d m M₀:ℝ}{L:NNReal}
 (e:C30RTod6ActualFiniteComparisonHalfGraph G U z d m M₀ L)(a:C30RTod6ActualFiniteRimJetExtraction Q)
 (ρ radius B price k₀ v₀:ℝ) where
 p:V
 t:ℝ→ℝ
 μpos:0<a.μ
 νpos:0<a.ν
 parameter:e.s=a.s₀
 event:actualStationaryGraphWrittenInclusion (actualGraphOddExtension e.b) p=a.z₀
 slopes:a.P₀=actualGraphVerticalPhysicalSlope (actualGraphOddExtension e.b)
 metric:G a.s₀ a.z₀=c30rTod6FinitePhysicalRegularSharpFamily Q a.X a.μ a.ν a.s₀ a.z₀
 here:p∈ball z radius
 foot:c30rTod6TheFootInTheActualFiniteGraphRoom p∈ball z radius
 cut:p 0=actualGraphFaceRadialCoordinate a.k t ρ
 small:p 0≤1
 timeBound:|t ρ|≤B
 factor:(c30rGlobalL Q a.s₀ (a.X (c30rTod6PhysicalNullRelabel a.μ a.ν a.z₀)))^(1/3:ℝ)≤price
 gravity:|a.k|≤k₀
 rotation:‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (a.velocity a.z₀)‖≤v₀

private theorem tod6_same_full_jet_pays_its_true_extracted_pressure_without_a_second_measurement
 {Q:ActualNormalizedErnstPotentials H}{G:ℝ→Cov2}{U:Set (ℝ×E)}{z:V}{d m M₀:ℝ}{L:NNReal}
 (e:C30RTod6ActualFiniteComparisonHalfGraph G U z d m M₀ L)(a:C30RTod6ActualFiniteRimJetExtraction Q)
 {ρ R B A k v:ℝ}(h:C30RTod6ComparisonObserverOnItsActualPositiveHalf e a ρ R B A k v)(cap:R≤d/2):
 (∀i,a.P₀ a.z₀ i=fderiv ℝ (actualGraphOddExtension e.b) h.p (endUnitAxis i)) ∧
 m≤stationaryGraphPressure (c30rTod6FinitePhysicalRegularSharpFamily Q a.X a.μ a.ν a.s₀) a.P₀ a.z₀:=by
 let w:=actualGraphOddExtension e.b
 let j:=actualGraphFullJetDisplay w h.p
 let B₀:=c30rTod6FinitePhysicalRegularSharpFamily Q a.X a.μ a.ν a.s₀
 have atp:actualGraphNativeFullJetEvent j=a.z₀:=h.event
 have rd:∀i:Ix3,a.P₀ a.z₀ i=j.2.2 i:=by
   intro i
   rw [h.slopes,←h.event]
   change (horizonWrittenDualVector (fderiv ℝ w (actualAxisRepack (actualStationaryGraphWrittenInclusion w h.p)).2)) i=_
   simp only [actualStationaryGraphWrittenInclusion,ContinuousLinearEquiv.apply_symm_apply]
   all_goals rfl
 have mm:G e.s a.z₀=B₀ a.z₀:=h.parameter ▸ h.metric
 have low:m≤actualGraphNativeFullJetPressure (G e.s) j:=(e.price h.p (mem_closedBall.mpr ((mem_ball.mp h.here).le.trans cap))).2
 have eq:actualGraphNativeFullJetPressure (G e.s) j=stationaryGraphPressure B₀ a.P₀ a.z₀:=by
   unfold actualGraphNativeFullJetPressure
   rw [atp]
   unfold stationaryGraphPressure
   simp only [mm,rd]
 exact ⟨fun i=>(rd i).trans (actualGraph_same_regraph_actual_slope_in_Appendix_axis w h.p i),eq ▸ low⟩

/-- A single exponent and one true price control the physical metric's
stationary lapse of all measured positive-gravity comparison limits near a
given parameter and angular foot. The graph derivative estimate, its cost,
and the pressure of the physical observer are consequences, not data. -/
theorem c30rTod6_the_actual_finite_comparison_family_has_one_positive_exponent_and_one_uniform_physical_base_lapse_price_at_all_its_own_true_small_spheres
 {I:Type*}(Q:ActualNormalizedErnstPotentials H)(G:ℝ→Cov2)(U:Set (ℝ×E))(Uo:IsOpen U)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i j) U)
 (gN:∀q∈U,(G q.1 q.2).det<0)(gY:∀q∈U,(G q.1 q.2).transpose=G q.1 q.2)
 (gL:∀q∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G q.1 q.2) v w=graphMinkowskiPair (A v) (A w))
 (c:ℝ)(z:V)(z0:z 0=0)(event:(c,actualAxisRepack.symm (0,z))∈U)
 (time:G c (actualAxisRepack.symm (0,z)) 0 0<0)(d m M₀:ℝ)(dp:0<d)(mp:0<m)(L:NNReal)
 (B A k₀ v₀:ℝ)(bp:0≤B)(cost:0≤A)(kp:0≤k₀)(vp:0≤v₀):
 ∃r>0,∃R>0,∀e:I→C30RTod6ActualFiniteComparisonHalfGraph G U z d m M₀ L,
 (∀i,(e i).s∈closedBall c r)→∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧
 ∀(i:I)(a:C30RTod6ActualFiniteRimJetExtraction Q)(ρ:ℝ),0≤ρ→
 C30RTod6ComparisonObserverOnItsActualPositiveHalf (e i) a ρ R B A k₀ v₀→
 |c30rTod6OriginalRimObserverLapse Q a.last|≤C*ρ^α:=by
 obtain ⟨r,rp,R,Rp,all⟩:=
   c30rTod6_all_actual_finite_comparison_limits_in_one_parameter_window_have_one_Holder_price_for_their_three_true_derivatives_across_the_same_regular_seam
       (I:=I) G U Uo gS gN gY gL c z z0 event time d m M₀ dp mp L
 let rad:=min R (d/4)
 let W:Opens V:=⟨ball z rad,isOpen_ball⟩
 have wr:(W:Set V)⊆ball z R:=ball_subset_ball (min_le_left _ _)
 have wd:(W:Set V)⊆ball z (d/4):=ball_subset_ball (min_le_right _ _)
 have hd:rad≤d/2:=by have h:rad≤d/4:=min_le_right _ _;linarith only [h,dp]
 refine ⟨r,rp,rad,lt_min Rp (by positivity),?_⟩
 intro e ss
 obtain ⟨α,C,ap,al,cp,sl⟩:=all e ss
 let P:=A/Real.sqrt m
 let cap:=P*(k₀*(1+C)+(3*C)*v₀)*(Real.exp (k₀*B))^α
 have pp:0≤P:=div_nonneg cost (Real.sqrt_nonneg _)
 have cp3:0≤3*C:=by positivity
 have cap0:0≤cap:=by dsimp only [cap];positivity
 refine ⟨α,cap,ap,al,cap0,?_⟩
 intro i a ρ hp cut
 let h:=e i
 let w:=actualGraphOddExtension h.b
 let U₀:Set E:=(fun x:E=>(h.s,x)) ⁻¹' U
 have par:ContDiff ℝ ∞ (fun x:E=>(h.s,x)):=contDiff_const.prodMk contDiff_id
 have op:IsOpen U₀:=Uo.preimage par.continuous
 have jet(k l:Ix4):ContDiffOn ℝ ∞ (fun x=>G h.s x k l) U₀:=(gS k l).comp par.contDiffOn (fun _ hh=>hh)
 have smooth:=c30rTod6_each_genuine_finite_comparison_half_graph_is_smooth_on_the_same_entire_signed_spatial_ball_from_its_positive_weak_law_and_measured_jet
   (G h.s) U₀ op jet (fun x hx=>gN (h.s,x) hx) (fun x hx=>gY (h.s,x) hx) (fun x hx=>gL (h.s,x) hx)
   h.refl h.b z z0 h.trace d m M₀ dp mp L h.posSmooth h.plane h.lips h.event h.price h.half
 have sw:ContDiffOn ℝ 1 w W:=(smooth.mono wd).of_le (by simp)
 have zero(x:V)(_hx:x∈W)(h0:x 0=0):w x=0:=by
   simp [w,actualGraphOddExtension,h0,h.trace x h0]
 have sch(k:Ix3):ActualGraphLocalScalarHolderBound W α C (chartDirectional (endUnitAxis k) w):=
   ⟨fun x hx=>((sl i).2 k).1 x (wr hx),fun x hx y hy=>((sl i).2 k).2 x (wr hx) y (wr hy)⟩
 obtain ⟨rd,lower⟩:=tod6_same_full_jet_pays_its_true_extracted_pressure_without_a_second_measurement h a cut hd
 let Z:=c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (a.velocity a.z₀)
 have raw:=c30rTod6_the_actual_extracted_finite_observer_has_an_explicit_base_lapse_from_only_the_three_reflected_slope_prices_and_the_two_original_null_rulers
    a w cut.p cut.μpos cut.νpos W cut.here cut.foot sw zero cut.t ρ B α C A m hp bp cut.timeBound ap al.le cp
    sch cut.event rd cut.cut cut.small mp lower cut.factor
 have sum:=add_le_add (mul_le_mul_of_nonneg_right cut.gravity (show 0≤1+C by linarith only [cp]))
      (mul_le_mul_of_nonneg_left cut.rotation cp3)
 have expo:(Real.exp (|a.k| * B))^α≤(Real.exp (k₀*B))^α:=
   Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right cut.gravity bp)) ap.le
 have non:0≤P*(k₀*(1+C)+(3*C)*v₀):=by positivity
 have bound:P*(|a.k| * (1+C)+(3*C)*‖Z‖)*(Real.exp (|a.k| * B))^α≤cap:=
   mul_le_mul (mul_le_mul_of_nonneg_left sum pp) expo (Real.rpow_nonneg (Real.exp_pos _).le _) non
 exact raw.trans (mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg hp α))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_finite_comparison_family_has_one_positive_exponent_and_one_uniform_physical_base_lapse_price_at_all_its_own_true_small_spheres
