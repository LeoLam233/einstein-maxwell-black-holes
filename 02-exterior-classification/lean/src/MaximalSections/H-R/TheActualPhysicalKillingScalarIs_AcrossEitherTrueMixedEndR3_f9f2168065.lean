import TOD6_OTHER_END_ACTUAL_STATIONARY_REFERENCE_PAIRING_CONTINUOUS
import C30RTod5TheOriginalCompactAngularBodyChoosesOneDepthAndOneSetOfNativeMetricPricesWithoutChangingAnyChartR5
import C30RSeatEndsTheOriginalContinuousStationaryMotionInEveryActuallyCountedRindlerPatchSuppliesItsWholeSignedSmoothKillingFieldInThatVeryPatchEvenWhenTheTwoNormalVertexIsMissingR3
import C30RTod5TheOriginalEndClockAndKillingNormHaveTheirOwnExactOrbitScalarReadsR2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open ClassificationInput C30RSeatEnds Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.Recovery
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

theorem c30rTod5_the_unchanged_physical_Killing_norm_is_continuous_everywhere_in_the_original_spacetime :
    Continuous (c30rOriginalF H):=by
  refine continuous_iff_continuousAt.mpr (fun p=>?_)
  let e:=extChartAt STModel p
  let z:=e p
  let V:=normWrittenFlowV (H.normWrittenOriginalFlow p)
  let f:=fun x:E=> -(chartB (coordTensor H.g p) x (V x) (V x))
  have hp:p∈e.source:=mem_extChartAt_source p
  have hz:z∈e.target:=e.map_source hp
  have sg:ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) z:=
    ((actualChartB_smooth H.g H.g_smooth p) z hz).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)
  have hi:ContDiffAt ℝ ∞ (fun x:E=>((0:ℝ),x)) z:=contDiffAt_const.prodMk contDiffAt_id
  have sv:ContDiffAt ℝ ∞ V z:=by
    have df:ContDiffAt ℝ ∞ (fderiv ℝ (H.normWrittenOriginalFlow p)) (0,z):=
      (H.norm_original_written_flow_smooth p hz).fderiv_right (by simp)
    exact (df.comp z hi).clm_apply contDiffAt_const
  have sc:ContinuousAt f z:=((sg.clm_apply sv).clm_apply sv).continuousAt.neg
  have ec:ContinuousAt e p:=(continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)
  refine (sc.comp ec).congr ?_
  filter_upwards [(isOpen_extChartAt_source p).eventually_mem hp] with q hq
  have wr:=H.norm_original_generator_is_same_T p (e.map_source hq)
  have vq:V (e q)=chartForward p q (H.T q):=by
    change V (e q)=chartForward p (e.symm (e q)) (H.T (e.symm (e q))) at wr
    rwa [e.left_inv hq] at wr
  change f (e q)=-(H.g q (H.T q) (H.T q))
  unfold f
  rw [vq,chartB_read_at_source H.g p q hq,chartBackward_forward p q hq]

theorem c30rTod5_the_unchanged_physical_Killing_norm_does_not_change_on_any_of_its_original_stationary_fibres
    (t:ℝ)(p:M):c30rOriginalF H (H.flow.eval t p)=c30rOriginalF H p:=by
  let L:=mfderiv STModel STModel (H.flow.eval t) p
  have mv:L (H.T p)=H.T (H.flow.eval t p):=
    stationaryGenerator_pushforward H.flow H.T H.complete_generator t p ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
  unfold c30rOriginalF
  rw [←mv]
  exact congrArg Neg.neg ((H.metric_stationary t).2 p (H.T p) (H.T p)).symm

/-- A different true room may be used at each mark, but the physical
budget is chosen before the shrinking radial scale. -/
theorem c30rTod5_local_true_stationary_norm_bounds_fit_one_uniform_positive_end_tail
    {C:Type*}[TopologicalSpace C][CompactSpace C](f:ℝ×C→ℝ)
    (localB:∀y:C,∃B≥0,∀ᶠ q:ℝ×C in 𝓝 ((0:ℝ),y),0<q.1→-B≤f q):
    ∃δ>0,∃B≥0,∀r∈Ioo (0:ℝ) δ,∀y:C,-B≤f (r,y):=by
  let Price(r _ B:ℝ)(y:C):Prop:=∀s∈Ioo (0:ℝ) r,-B≤f (s,y)
  have mono : ∀ {r d K r' d' K':ℝ},r'≤r→d'≤d→K≤K'→∀y,Price r d K y→Price r' d' K' y:=by
    intro r d K r' d' K' rr _ KK y P s ss
    exact (neg_le_neg KK).trans (P s ⟨ss.1,ss.2.trans_le rr⟩)
  have loc(y:C):∃r d B:ℝ,0<r ∧ 0<d ∧ 0≤B ∧ ∃U:Set C,IsOpen U ∧ y∈U ∧ ∀z∈U,Price r d B z:=by
    obtain ⟨B,Bp,h⟩:=localB y
    rw [Filter.Eventually,nhds_prod_eq] at h
    obtain ⟨S,hs,V,hv,sub⟩:=Filter.mem_prod_iff.mp h
    obtain ⟨r,rp,rs⟩:=Metric.mem_nhds_iff.mp hs
    obtain ⟨U,uv,uo,yu⟩:=mem_nhds_iff.mp hv
    refine ⟨r,1,B,rp,zero_lt_one,Bp,U,uo,yu,?_⟩
    intro z zu s ss
    have sb:s∈Metric.ball (0:ℝ) r:=by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ss.1]
      exact ss.2
    exact sub (show (s,z)∈S×ˢV from ⟨rs sb,uv zu⟩) ss.1
  obtain ⟨r,_,B,rp,_,Bp,all⟩:=c30rTod5_a_single_late_physical_radius_and_spatial_lower_bound_fit_every_true_angular_chart Price (@mono) loc
  exact ⟨r,rp,B,Bp,fun s ss y=>all y s ss⟩

set_option maxHeartbeats 0 in
/-- At a possibly unachieved corner a smooth written Killing field
and its genuine signed matrix bound the actual scalar on the open
positive side. No physical point is introduced at an unachieved corner. -/
theorem c30rTod5_both_mixed_physical_rindler_writers_give_one_lower_bound_of_their_unchanged_original_Killing_norm_on_the_whole_true_deep_body
    {C:Type*}[TopologicalSpace C][CompactSpace C]
    (Y:Ω×C→M)(κ η:ℝ)(ep:0<η)(F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
    (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
       (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
       Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
    (atlas:OriginalFiniteTrueAllTimeRindlerAtlas H Y κ):
    ∃δ>0,∃B≥0,∀r∈Ioo (0:ℝ) δ,∀y:C,-B≤c30rOriginalF H (Y ((r,r),y)):=by
  classical
  obtain ⟨A,_⟩:=atlas
  apply c30rTod5_local_true_stationary_norm_bounds_fit_one_uniform_positive_end_tail (fun q:ℝ×C=>c30rOriginalF H (Y ((q.1,q.1),q.2)))
  intro y
  let P:=A y
  let x:=c30rTod5LiftArmScreen (P.θ y)
  obtain ⟨O,K,op,xo,sub,smooth,push⟩:=
    a_true_mixed_material_patch_itself_pays_its_full_smooth_signed_Killing_field_from_the_positive_time_law_and_no_prior_differentiability_of_its_angular_labels H Y κ η ep F fc id₀ act y P
  let f:=fun z:E=> -(chartB P.g z (K z) (K z))
  have cK:ContDiffAt ℝ ∞ K x:=smooth.contDiffAt (op.mem_nhds xo)
  have gC(i j:Ix4):ContDiffAt ℝ ∞ (fun z=>P.g z i j) x:=
    (P.smooth i j).1.contDiffAt (P.O.isOpen.mem_nhds (sub xo))
  have kc(i:Ix4):ContDiffAt ℝ ∞ (fun z=>K z i) x:=(axisRead i).contDiff.contDiffAt.comp x cK
  have df:ContDiffAt ℝ ∞ f x:=by
    unfold f
    simp only [chartB_eval]
    apply ContDiffAt.neg
    exact ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>(gC i j).mul ((kc i).mul (kc j))))
  have vC:ContinuousAt f x:=df.continuousAt
  let B:=|f x|+1
  have lo:-B<f x:=by dsimp only [B];linarith only [neg_abs_le (f x)]
  let D:=fun q:ℝ×C=>c30rTod5LiftArmScreen (P.θ q.2)+q.1 • (eAxis 0+eAxis 1)
  have D0:D (0,y)=x:=by simp [D,x]
  have ly:y∈P.θ.source:=P.use P.center
  have tc:ContinuousAt (fun q:ℝ×C=>P.θ q.2) (0,y):=(P.θ.continuousAt ly).comp continuous_snd.continuousAt
  have liftc:Continuous c30rTod5LiftArmScreen:=(continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have dc:ContinuousAt D (0,y):=(liftc.continuousAt.comp tc).add (continuousAt_fst.smul continuousAt_const)
  have good:∀ᶠ q:ℝ×C in 𝓝 (0,y),D q∈O:=(D0 ▸ dc.tendsto).eventually (op.mem_nhds xo)
  have lower:∀ᶠ q:ℝ×C in 𝓝 (0,y),-B<f (D q):=(D0 ▸ dc.tendsto).eventually (vC.eventually (Ioi_mem_nhds lo))
  have src:∀ᶠ q:ℝ×C in 𝓝 (0,y),q.2∈P.θ.source:=continuous_snd.continuousAt.eventually (P.θ.open_source.mem_nhds ly)
  refine ⟨B,add_nonneg (abs_nonneg _) zero_le_one,?_⟩
  filter_upwards [good,lower,src] with q zO low qS W
  let z:=D q
  have axes:z 0=q.1 ∧ z 1=q.1 ∧ (z 2,z 3)=P.θ q.2:=by
    dsimp only [z,D]
    simp [c30rTod5LiftArmScreen,eAxis]
  have z₀:0<z 0:=axes.1.symm ▸ W
  have z₁:0<z 1:=axes.2.1.symm ▸ W
  have xt:=P.positive_room z (sub zO) z₀ z₁
  have eq:P.X z=Y ((q.1,q.1),q.2):=by
    rw [xt.2.2.1,axes.1,axes.2.1,axes.2.2,P.θ.left_inv qS]
  have eqf:f z=c30rOriginalF H (Y ((q.1,q.1),q.2)):=by
    have raw:chartB P.g z (K z) (K z)=chartB (restMassActualNativeSpacetimeTensorPull P.X H.g) z (K z) (K z):=by
      simp only [chartB_eval,xt.2.2.2.1]
    calc
      f z= -(chartB (restMassActualNativeSpacetimeTensorPull P.X H.g) z (K z) (K z)):=congrArg Neg.neg raw
      _= -(H.g (P.X z) (H.T (P.X z)) (H.T (P.X z))):=by
        rw [actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g P.X z (K z) (K z)]
        change -(H.g (P.X z) (mfderiv STModel STModel P.X z (K z)) (mfderiv STModel STModel P.X z (K z)))=_
        rw [push z zO z₀ z₁]
      _=_:=congrArg (c30rOriginalF H) eq
  exact eqf ▸ low.le

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_unchanged_physical_Killing_norm_is_continuous_everywhere_in_the_original_spacetime
#print axioms EMClassification.Tod4.c30rTod5_both_mixed_physical_rindler_writers_give_one_lower_bound_of_their_unchanged_original_Killing_norm_on_the_whole_true_deep_body
