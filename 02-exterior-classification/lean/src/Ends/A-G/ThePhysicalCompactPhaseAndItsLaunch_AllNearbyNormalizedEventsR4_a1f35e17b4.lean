import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2
import C30RSeatEndsEveryFiniteRatioWindowInTheActualChargedExtremeEndHasItsUniformAllTimeLinearMetricAndFaradayJetLimitWithRespectToThePhysicalSmallRadiusInItsOwnReferenceRoomR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

theorem an_arbitrary_actual_phase_and_positive_launch_point_has_a_genuine_smooth_receiving_gaussian_room_with_a_finite_ratio_bound_and_its_own_original_angle_width
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(k:C)→OriginalNativeChargedHorizonRoom H j k)
 (width:C→ℝ)(wp:∀k,0<width k)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (i:C)(p:ℝ×E)(rp:0<axisRead 1 p.2)(launch:chargedGaussianAngleProjection p.2∈(chartAt Y i).target):
 ∃k:C,∃B>0,∃O:Set (ℝ×E),IsOpen O ∧ p∈O ∧
 let c:=chartAt Y k;let e:=chartAt Y i;let F:=actualChargedCorotatingReceiver i k Γ Φ
 let V:=originalChargedGaussianWrittenRoom B (Metric.ball (c k) (width k))
 ContDiffOn ℝ ∞ F O ∧ MapsTo F O V ∧
 ∀q∈O,let y:=Φ (e.symm (chargedGaussianAngleProjection q.2),q.1-Real.log (axisRead 1 q.2))
  0<axisRead 1 q.2 ∧ chargedGaussianAngleProjection q.2∈e.target ∧ y∈c.source ∧ c y∈Metric.ball (c k) (width k):=by
 let e:=chartAt Y i
 let u:=fun a:ℝ×E=>chargedGaussianAngleProjection a.2
 let r:=fun a:ℝ×E=>axisRead 1 a.2
 let X:=fun a:ℝ×E=>Φ (e.symm (u a),a.1-Real.log (r a))
 let k:=X p;let c:=chartAt Y k;let F:=actualChargedCorotatingReceiver i k Γ Φ
 let B:=|axisRead 1 (F p)|+1;let V:=originalChargedGaussianWrittenRoom B (Metric.ball (c k) (width k))
 have bp:0<B:=by dsimp only [B];positivity
 have hsrc:k∈c.source:=mem_chart_source _ _
 have hball:c k∈Metric.ball (c k) (width k):=Metric.mem_ball_self (wp k)
 have rc:Continuous r:=(axisRead 1).continuous.comp continuous_snd
 have ac:Continuous u:=chargedGaussianAngleProjection.continuous.comp continuous_snd
 have ain:ContinuousAt (e.symm ∘ u) p:=ContinuousAt.comp (g:=e.symm) (f:=u) (e.continuousAt_symm launch) ac.continuousAt
 have rt:ContinuousAt (fun q:ℝ×E=>q.1-Real.log (r q)) p:=continuousAt_fst.sub (rc.continuousAt.log rp.ne')
 have xc:ContinuousAt X p:=ContinuousAt.comp (g:=Φ) (f:=fun q:ℝ×E=>(e.symm (u q),q.1-Real.log (r q))) sm.continuous.continuousAt (ain.prodMk rt)
 have fc:=the_actual_compact_phase_angular_recut_is_jointly_smooth_in_its_original_source_and_receiver_charts_on_each_positive_ratio_window Γ gs W Φ sm ic i k p rp launch hsrc
 have rat:F p∈V:=by
   change axisRead 1 (F p)∈Ioo (-B) B ∧ _∈(univ:Set ℝ) ∧ chargedGaussianAngleProjection (F p)∈Metric.ball (c k) (width k)
   refine ⟨abs_lt.mp (lt_add_one _),mem_univ _,?_⟩
   have coord:chargedGaussianAngleProjection (F p)=c k:=by
     ext <;>simp [F,actualChargedCorotatingReceiver,originalChargedNativePhaseVector,k,X,e,c,r,u,originalLinearPhaseReading,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
   rw [coord];exact hball
 have vo:IsOpen V:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
 let N:Set (ℝ×E):={q|0<r q ∧ u q∈e.target ∧ X q∈c.source ∧ c (X q)∈Metric.ball (c k) (width k) ∧ F q∈V}
 have cX:ContinuousAt (c ∘ X) p:=ContinuousAt.comp (f:=X) (g:=c) (c.continuousAt hsrc) xc
 have zN:N∈𝓝 p:=by
   filter_upwards [rc.continuousAt.eventually (Ioi_mem_nhds rp),ac.continuousAt.eventually (e.open_target.mem_nhds launch),
    xc.eventually (c.open_source.mem_nhds hsrc),cX.eventually (Metric.isOpen_ball.mem_nhds hball),
    fc.continuousAt.eventually (vo.mem_nhds rat)] with q h h₁ h₂ h₃ h₄
   exact ⟨h,h₁,h₂,h₃,h₄⟩
 obtain ⟨O,sub,oo,op⟩:=mem_nhds_iff.mp zN
 refine ⟨k,B,bp,O,oo,op,?_,fun _ h=>(sub h).2.2.2.2,?_⟩
 · intro q qO;have h:=sub qO
   exact (the_actual_compact_phase_angular_recut_is_jointly_smooth_in_its_original_source_and_receiver_charts_on_each_positive_ratio_window Γ gs W Φ sm ic i k q h.1 h.2.1 h.2.2.1).contDiffWithinAt
 · intro q h;exact ⟨(sub h).1,(sub h).2.1,(sub h).2.2.1,(sub h).2.2.2.1⟩

theorem every_genuine_bounded_positive_receiving_ratio_reaches_its_own_smooth_original_four_dimensional_material_room_at_all_sufficiently_small_dilations
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(k:C)(A:OriginalNativeChargedHorizonRoom H j k)
 (B d:ℝ)(bp:0<B)(bd:d≤A.d):
 ∃η>0,∀ε∈Ioo (0:ℝ) η,∀z∈originalChargedGaussianWrittenRoom B (Metric.ball (chartAt Y k k) d),
  MDifferentiableAt NativeSpaceTimeModel STModel (originalChargedGaussianAngularWriter j k) (actualNHDilation ε z):=by
 have ap:0<A.δ:=A.positive.1.trans_le A.width
 let η:=A.δ/(B+1)
 have pp:0<B+1:=by linarith
 refine ⟨η,div_pos ap pp,?_⟩
 intro ε ep z bz
 apply ((A.physical _ ?_).1.mdifferentiableAt (by simp))
 obtain ⟨_,r,t,w⟩:=actualNH_same_native_dilation_axis_reads ε z
 have ang:chargedGaussianAngleProjection (actualNHDilation ε z)=chargedGaussianAngleProjection z:=Prod.ext t w
 change axisRead 1 (actualNHDilation ε z)∈Ioo (-A.δ) A.δ ∧ axisRead 0 (actualNHDilation ε z)∈(univ:Set ℝ) ∧ chargedGaussianAngleProjection (actualNHDilation ε z)∈A.O
 rw [r,ang]
 refine ⟨abs_lt.mp ?_,mem_univ _,A.ball (Metric.ball_subset_closedBall ((Metric.ball_subset_ball bd) bz.2.2))⟩
 rw [abs_mul,abs_of_pos ep.1]
 exact (mul_lt_mul_of_pos_left ((abs_lt.mpr bz.1).trans (lt_add_one B)) ep.1).trans ((lt_div_iff₀ pp).mp ep.2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_arbitrary_actual_phase_and_positive_launch_point_has_a_genuine_smooth_receiving_gaussian_room_with_a_finite_ratio_bound_and_its_own_original_angle_width
#print axioms EMClassification.C30RSeatEnds.every_genuine_bounded_positive_receiving_ratio_reaches_its_own_smooth_original_four_dimensional_material_room_at_all_sufficiently_small_dilations
