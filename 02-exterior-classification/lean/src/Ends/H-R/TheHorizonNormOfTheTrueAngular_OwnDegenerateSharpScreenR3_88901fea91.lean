import C30RSeatEndsTheActualThreeADMPotentialsHaveOneStationarySheetTraceInvariantUnderBothTheTrueStationaryMotionAndItsPhysicalCorotatingChargedDriftOnTheVerySameZeroGravityEnd
import C30RSeatEndsEachOriginalDegenerateEinsteinMaxwellHorizonRoomWithItsActualSolenoidalDensitySatisfiesTheFullMetricFlowVariationLawOfItsOwnPhysicalDriftR6
namespace EMClassification.C30RSeatEnds
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)


private theorem original_motion_reader
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 (P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(p0:∀x,P (0,x)=x)(i:C)(z:Ω)(zt:z∈(chartAt Ω i).target):
 let e:=chartAt Ω i
 let read:=fun w:ℝ×Ω=>e (P (w.1,e.symm w.2))
 let gen:=fun y:Ω=>fderiv ℝ read (0,y) (1,0)
 let X:=fun x:C=>mfderiv RModel PC (fun t:ℝ=>P (t,x)) 0 (1:ℝ)
 ContDiffAt ℝ ∞ gen z ∧ gen z=mfderiv PC PC e (e.symm z) (X (e.symm z)):=by
 intro e read gen X
 have inv:ContMDiffAt PC PC ∞ e.symm z:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds zt)
 have forward:ContMDiffAt PC PC ∞ e (P (0,e.symm z)):=by
   rw [p0];exact (contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds (e.map_target zt))
 have in':ContMDiffAt 𝓘(ℝ,ℝ×Ω) PC ∞ (fun w:ℝ×Ω=>P (w.1,e.symm w.2)) (0,z):=
   ps.contMDiffAt.comp _ ((contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk (inv.comp _ (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)))
 have rr:ContDiffAt ℝ ∞ read (0,z):=contMDiffAt_iff_contDiffAt.mp (forward.comp (0,z) in')
 refine ⟨(((rr.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp z (contDiffAt_const.prodMk contDiffAt_id)),?_⟩
 let c:=fun t:ℝ=>P (t,e.symm z)
 have c₀:c 0=e.symm z:=p0 _
 have cS:ContMDiff RModel PC ∞ c:=ps.comp (contMDiff_id.prodMk contMDiff_const)
 have pair:HasDerivAt (fun t:ℝ=>(t,z)) (1,0) 0:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
 have actual:HasDerivAt (e∘c) (gen z) 0:=(rr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>(t,z)) (0:ℝ) pair
 have cd:=((forward.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 (cS.mdifferentiableAt (by simp)).hasMFDerivAt)
 have md:HasDerivAt (e∘c) (mfderiv PC PC e (c 0) (mfderiv RModel PC c 0 (1:ℝ))) 0:=(hasMFDerivAt_iff_hasFDerivAt.mp cd).hasDerivAt
 have Eq:=actual.unique md
 change gen z=mfderiv PC PC e (c 0) (X (e.symm z)) at Eq
 let value:=fun a:C=>(mfderiv PC PC e a (show Ω from X (e.symm z)):Ω)
 exact Eq.trans (congrArg value c₀)

/-- Both velocities before and after changing the angular frame are the actual
derivative of this single physical action.  Its squared norm is read with the
original positive Gaussian Gram, including at a fixed point. -/
theorem the_same_genuine_stationary_angular_generator_on_a_true_degenerate_horizon_has_its_smooth_nonnegative_square_in_the_actual_charged_angular_frame
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(p0:∀x,P (0,x)=x)(i:C)(z:Ω)
 (live:z∈Metric.ball (chartAt Ω i i) (A i).d):
 let e:=chartAt Ω i
 let X:=fun x:C=>mfderiv RModel PC (fun t:ℝ=>P (t,x)) 0 (1:ℝ)
 let q:=fun x:C=>actualOriginalChargedTangentGram A x (X x) (X x)
 let gen:=fun y:Ω=>fderiv ℝ (fun v:ℝ×Ω=>e (P (v.1,e.symm v.2))) (0,y) (1,0)
 let g:=fun y:Ω=>originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
 (q∘e.symm)=ᶠ[𝓝 z](fun y=>g y (gen y) (gen y)) ∧ ContDiffAt ℝ ∞ (q∘e.symm) z ∧ 0≤q (e.symm z):=by
 intro e X q gen g
 have inside(y:Ω)(v:y∈Metric.ball (chartAt Ω i i) (A i).d):y∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall v))
 have paid(y:Ω)(v:y∈Metric.ball (chartAt Ω i i) (A i).d):q (e.symm y)=g y (gen y) (gen y):=by
   have tar:=inside y v
   have zz:e (e.symm y)∈Metric.ball (e i) (A i).d:=(e.right_inv tar).symm ▸ v
   have h:=every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative A i (e.symm y) (e.map_target tar) zz (X (e.symm y)) (X (e.symm y))
   change q (e.symm y)=g (e (e.symm y)) (mfderiv PC PC e (e.symm y) (X (e.symm y))) (mfderiv PC PC e (e.symm y) (X (e.symm y))) at h
   have wr:gen y=mfderiv PC PC e (e.symm y) (X (e.symm y)):=(original_motion_reader P ps p0 i y tar).2
   simpa only [e.right_inv tar,←wr] using h
 have germ:(q∘e.symm)=ᶠ[𝓝 z](fun y=>g y (gen y) (gen y)):=by
   filter_upwards [Metric.isOpen_ball.mem_nhds live] with y hy; exact paid y hy
 have sm:ContDiffAt ℝ ∞ g z:=(each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift A owns Γ gs gp pde i z live).1
 have ys:ContDiffAt ℝ ∞ gen z:=(original_motion_reader P ps p0 i z (inside z live)).1
 refine ⟨germ,((sm.clm_apply ys).clm_apply ys).congr_of_eventuallyEq germ,?_⟩
 rw [paid z live]
 let v:=chargedGaussianAngleInjection z
 have phys:v∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   have h:actualSingleNullCollarRead v=(0,0,z):=by ext <;>simp [v,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,h]
   have d₀:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
   exact ⟨⟨neg_lt_zero.mpr d₀,d₀⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall live)⟩
 obtain ⟨aa,dd⟩:=(owns i).1.2.2.2.2.2 v phys
 let α:=(A i).A.a v;let β:=(A i).A.b v;let δ:=(A i).A.c v
 change 0<α at aa;change 0<α*δ-β^2 at dd
 change 0≤originalChargedAngularGram (A i).A v (gen z) (gen z)
 rw [originalChargedAngularGram_apply]
 change 0≤α*(gen z).1*(gen z).1+β*((gen z).1*(gen z).2+(gen z).2*(gen z).1)+δ*(gen z).2*(gen z).2
 apply (mul_nonneg_iff_of_pos_left aa).mp
 nlinarith only [sq_nonneg (α*(gen z).1+β*(gen z).2),mul_nonneg dd.le (sq_nonneg (gen z).2)]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_stationary_angular_generator_on_a_true_degenerate_horizon_has_its_smooth_nonnegative_square_in_the_actual_charged_angular_frame
