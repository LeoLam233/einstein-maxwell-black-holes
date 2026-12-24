import C30RSeatEndsOnEachActualPositiveSwitchOfTheCanonicalExtremeEndThePhysicalParameterizedCapPulledThroughItsGenuineInverseIsTheLiteralFourDimensionalErnstLimitOfTheSameField
import C30RSeatEndsTheRealNormalizedExtremeSwitchHasItsUnroundedRadiusOnAnActualOpenNeighborhoodOfEveryPointOfItsClosedPhysicalRatioAnnulusOnEachGenuineSignedPage
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ContinuousLinearMap Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
variable {H:ClassificationInput (M:=M) (S:=U)}{K:Set (C30RBase H)}{d:K→ℝ}{T I:Type*}[Fintype I]
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
variable {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}



/-- In particular no C¹ price obtained by differentiating an equality only
on the closed switch is used.  All the genuine coordinate, Gaussian
flight and cutoff-radius identifications persist across either endpoint. -/
theorem every_real_positive_normalized_extreme_switch_point_on_either_sheet_has_a_full_open_germ_of_physical_flight_and_receiving_coordinates_with_its_literal_radius
 (σ side gap ε l η:ℝ)(sg:σ^2=1)(ss:side^2=1)(gp:0<gap)(ep:0<ε)
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×C=>P.eval t.1 t.2))
 (θ:OpenPartialHomeomorph C Ω)(forward:ContMDiffOn PC PC ∞ θ θ.source)(back:ContMDiffOn PC PC ∞ θ.symm θ.target)
 (Γ:C→ℝ)(gs:Continuous Γ)(i:C)(δ:ℝ)(j:T)(z:E):
 let c:=chartAt Ω i
 let a:=c30rTod5CanonicalTravelSlots
 let β:=fun w:E=>(a w).2.2
 let r:=fun w:E=>(a w).2.1
 let y:=fun w:E=>P.eval (-(a w).1/ε) (c.symm (β w))
 let h:=actualChargedExtremeSignedSwitchInverse L σ side gap ε P θ i
 let Z:=fun w:E=>(actualAxisRepack (h w)).2
 let tg:=((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target
 β z∈Metric.ball (c i) δ→β z∈c.target→y z∈θ.source→Z z∈tg → (r z ∈ Icc (1/2:ℝ) 1) → 
 l < -Real.log (ε*r z)→Γ (y z)*(ε*r z)∈Ioo (0:ℝ) η→
 ∀ᶠ w in 𝓝 z,β w∈Metric.ball (c i) δ ∧ β w∈c.target ∧ y w∈θ.source ∧ Z w∈tg ∧
 1/4<r w ∧ l < -Real.log (ε*r w) ∧ Γ (y w)*(ε*r w)∈Ioo (0:ℝ) η ∧
 c30rTod5PhysicalSignedEndRadius ε ((L.symm (Z w)).1/gap)=ε*r w ∧
 DifferentiableAt ℝ h w ∧ IsUnit (actualChartJacobian h w).det ∧ actualChartJacobian h w 0 0=σ/ε ∧
 ∀b:Ix3,actualChartJacobian h w 0 b.succ=0:=by
 intro c a β r y h Z tg deep ct yt zt rr late small
 have bc:Continuous β:=chargedGaussianAngleProjection.continuous
 have rc:Continuous r:=(axisRead 1).continuous
 have tc:Continuous (fun w:E=> -(a w).1/ε):=(axisRead (0:Ix4)).continuous.neg.div_const _
 have ce:ContMDiffAt PC PC ∞ (c.symm:Ω→C) (β z):=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (c.open_target.mem_nhds ct)
 have cx:ContinuousAt (fun w:E=>c.symm (β w)) z:=ce.continuousAt.comp bc.continuousAt
 have yc:ContinuousAt y z:=flow.continuous.continuousAt.comp (tc.continuousAt.prodMk cx)
 have oz:0<r z:=lt_of_lt_of_le (by norm_num) rr.1
 have rho:Continuous (fun w:E=>ε*r w):=continuous_const.mul rc
 have logC:ContinuousAt (fun w:E=> -Real.log (ε*r w)) z:=(ContinuousAt.comp (f:=fun w:E=>ε*r w) (g:=Real.log) (x:=z) (Real.continuousAt_log (mul_pos ep oz).ne') rho.continuousAt).neg
 have gc:ContinuousAt (fun w:E=>Γ (y w)*(ε*r w)) z:=(gs.continuousAt.comp yc).mul rho.continuousAt
 have sideN:side≠0:=by intro hh;rw [hh] at ss;norm_num at ss
 have yEq(w:E):P.eval (-(σ*(σ*(a w).1/ε))) (c.symm (β w))=y w:=by
   change P.eval _ _=P.eval (-(a w).1/ε) _
   congr 1
   field_simp;linear_combination -(a w).1*sg
 have co(w:E)(hw:β w∈c.target)(hy:y w∈θ.source):ContDiffAt ℝ ∞ h w ∧ IsUnit (actualChartJacobian h w).det ∧
     actualChartJacobian h w 0 0=σ/ε ∧ ∀b:Ix3,actualChartJacobian h w 0 b.succ=0:=
   the_true_inverse_material_chart_of_the_extreme_signed_switch_has_a_smooth_physical_inverse_and_exactly_the_required_nonsingular_temporal_coframe L σ side gap ε sg sideN gp.ne' ep.ne' P flow θ forward back i w hw ((yEq w).symm ▸ hy)
 have Zc:ContinuousAt Z z:=continuous_snd.continuousAt.comp
   (actualAxisRepack.continuous.continuousAt.comp (co z ct yt).1.continuousAt)
 have tgo:IsOpen tg:=((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).open_target
 have rz:1/4<r z:=by linarith [rr.1]
 have rad:=the_rounded_radius_of_the_same_installed_extreme_cap_in_its_actual_signed_inverse_coordinates_agrees_as_a_germ_with_its_true_ratio_on_the_entire_closed_switch L σ side gap ε ss gp ep P θ i z rr
 filter_upwards [bc.continuousAt (Metric.isOpen_ball.mem_nhds deep),bc.continuousAt (c.open_target.mem_nhds ct),
   yc (θ.open_source.mem_nhds yt),Zc (tgo.mem_nhds zt),rc.continuousAt (lt_mem_nhds rz),
   logC (lt_mem_nhds late),gc (isOpen_Ioo.mem_nhds small),rad] with w hd hc hy ht hw hl hg hr
 exact ⟨hd,hc,hy,ht,hw,hl,hg,hr,(co w hc hy).1.differentiableAt (by simp),(co w hc hy).2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_real_positive_normalized_extreme_switch_point_on_either_sheet_has_a_full_open_germ_of_physical_flight_and_receiving_coordinates_with_its_literal_radius
