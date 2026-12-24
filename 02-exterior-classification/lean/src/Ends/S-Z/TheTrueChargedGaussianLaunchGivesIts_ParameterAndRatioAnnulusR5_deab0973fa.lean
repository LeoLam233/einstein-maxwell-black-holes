import C30RSeatEndsTheActualChargedGaussianAngularLaunchOfEveryDegenerateEndReadsTheSameStrictlyTimelikeUnitRatioLimitJointlyOnTheFullErnstIntervalR7
import C30RSeatEndsOnTheWholePhysicalSwitchAnnulusTheActualErnstExtremeModelIsAJointlySmoothFirstJetInItsTrueRatioLaunchAngleAndOriginalParameterWithStrictLorentzClockAtEveryPositiveRatioR2
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Matrix.Norms.Elementwise Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)

local notation "Ω₃" => (ℝ×(ℝ×ℝ))

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]

theorem the_same_genuine_charged_gaussian_launch_gives_a_jointly_smooth_safe_Ernst_switch_matrix_at_every_physical_ratio_whose_four_dimensional_reader_is_independent_of_all_stationary_time
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P (orientedStationaryTime up z.1) z.2))
 (p0:∀y,P (orientedStationaryTime up 0) y=y)
 (horizon:C→(ℝ×(ℝ×ℝ)))(hm:ContMDiff PC 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ horizon)
 (i:C)(s r:ℝ)(y:Ω)(rp:0<r)(ss:s∈Icc (0:ℝ) 1)(live:y∈Metric.ball (chartAt Ω i i) (A i).d):
 let z:=fun w:ℝ×Ω=>originalChargedNativePhaseVector (0,w.1,w.2)
 let M:ℝ×(ℝ×Ω)→Matrix Ix4 Ix4 ℝ:=fun v=>originalSharpExtremePhysicalLimit A Γ horizon P up i v.1 (z v.2)
 ContDiffAt ℝ ∞ M (s,r,y) ∧ (M (s,r,y)).det<0 ∧ ((M (s,r,y))⁻¹) 0 0<0 ∧
 ∀(par:ℝ)(w:E),originalSharpExtremePhysicalLimit A Γ horizon P up i par w=M (par,axisRead 1 w,chargedGaussianAngleProjection w):=by
 intro z M
 let e:=chartAt Ω i
 let X:=fun q:ℝ×Ω=>e (P (orientedStationaryTime up q.1) (e.symm q.2))
 let g:=fun v:Ω=>originalChargedAngularGram (A i).A (chargedGaussianAngleInjection v)
 let V:=fun v:Ω=>fderiv ℝ X (0,v) (1,0)
 let W:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm)
 let pot:=horizon∘e.symm
 have tar:y∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall live))
 have inv:ContMDiffAt PC PC ∞ e.symm y:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds tar)
 have forward:ContMDiffAt PC PC ∞ e (P (orientedStationaryTime up 0) (e.symm y)):=by
   rw [p0];exact (contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds (e.map_target tar))
 have inn:ContMDiffAt 𝓘(ℝ,ℝ×Ω) PC ∞ (fun v:ℝ×Ω=>P (orientedStationaryTime up v.1) (e.symm v.2)) (0,y):=
   ps.contMDiffAt.comp _ ((contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk (inv.comp _ (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)))
 have xs:ContDiffAt ℝ ∞ X (0,y):=contMDiffAt_iff_contDiffAt.mp (forward.comp (0,y) inn)
 have vm:ContDiffAt ℝ ∞ V y:=((xs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp y (contDiffAt_const.prodMk contDiffAt_id)
 obtain ⟨gm,wm,_⟩:=each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift A owns Γ gs gp pde i y live
 have pm:ContDiffAt ℝ ∞ pot y:=contMDiffAt_iff_contDiffAt.mp ((hm _).comp _ inv)
 have Γm:ContDiffAt ℝ ∞ (Γ∘e.symm) y:=contMDiffAt_iff_contDiffAt.mp ((gs _).comp _ inv)
 obtain ⟨sym,pos,_⟩:=the_same_two_true_angular_pivots_of_the_original_charged_Gaussian_screen_supply_its_symmetric_positive_bilinear_form_and_its_exact_native_area (A i) (owns i).1 y live
 let N:=fun (v:ℝ×(ℝ×Ω))(a b:Ix4)=>originalExtremeSharpHorizonSlot (g v.2.2) (Γ (e.symm v.2.2)) v.2.1 (W v.2.2) (V v.2.2) v.1 (pot v.2.2).1 (pot v.2.2).2.1 (pot v.2.2).2.2 a b
 have yv(v:ℝ×Ω):chargedGaussianAngleProjection (z v)=v.2:=by ext <;>simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
 have rv(v:ℝ×Ω):axisRead 1 (z v)=v.1:=by simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 have equal:M=N:=by
   funext v a b
   simp only [M,N,originalSharpExtremePhysicalLimit,yv,rv,g,V,W,pot,X,e,Function.comp_apply]
 have projection:ContDiff ℝ ∞ (fun q:ℝ×(ℝ×Ω)=>q.2.2):=contDiff_snd.comp contDiff_snd
 have gammaSmooth : ContDiffAt ℝ ∞ (fun q:ℝ×(ℝ×Ω)=>Γ (e.symm q.2.2)) (s,r,y):=by
   change ContDiffAt ℝ ∞ ((Γ ∘ e.symm) ∘ (fun q:ℝ×(ℝ×Ω)=>q.2.2)) (s,r,y)
   exact ContDiffAt.comp (g:=Γ ∘ e.symm) (f:=fun q:ℝ×(ℝ×Ω)=>q.2.2) (s,r,y) Γm projection.contDiffAt
 have potS : ContDiffAt ℝ ∞ (fun q:ℝ×(ℝ×Ω)=>pot q.2.2) (s,r,y):=by
   change ContDiffAt ℝ ∞ (pot ∘ (fun q:ℝ×(ℝ×Ω)=>q.2.2)) (s,r,y)
   exact ContDiffAt.comp (g:=pot) (f:=fun q:ℝ×(ℝ×Ω)=>q.2.2) (s,r,y) pm projection.contDiffAt
 change ContDiffAt ℝ ∞ g y at gm
 change ContDiffAt ℝ ∞ W y at wm
 have lift {Z:Type}[NormedAddCommGroup Z][NormedSpace ℝ Z](F:Ω→Z)(hsF:ContDiffAt ℝ ∞ F y):
    ContDiffAt ℝ ∞ (fun q:ℝ×(ℝ×Ω)=>F q.2.2) (s,r,y):=hsF.comp _ projection.contDiffAt
 have paid:=the_sharp_static_time_extreme_model_in_the_original_physical_ratio_and_angle_and_its_parameter_is_jointly_smooth_through_every_positive_radius_with_strictly_negative_inverse_time_and_determinant
   (fun v:ℝ×(ℝ×Ω)=>g v.2.2) (fun v:ℝ×(ℝ×Ω)=>V v.2.2) (fun v:ℝ×(ℝ×Ω)=>W v.2.2) (fun v:ℝ×(ℝ×Ω)=>(pot v.2.2).1)
   (fun v:ℝ×(ℝ×Ω)=>(pot v.2.2).2.1) (fun v:ℝ×(ℝ×Ω)=>(pot v.2.2).2.2) (fun v:ℝ×(ℝ×Ω)=>Γ (e.symm v.2.2)) (s,r,y) ss rp
   (lift g gm) (lift V vm) (lift W wm) potS.fst potS.snd.fst potS.snd.snd gammaSmooth (gp _) sym pos
 refine ⟨equal.symm ▸ paid.1,equal.symm ▸ paid.2.1,equal.symm ▸ paid.2.2,?_⟩
 intro par w
 funext a b
 simp only [M,originalSharpExtremePhysicalLimit,yv,rv]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_charged_gaussian_launch_gives_a_jointly_smooth_safe_Ernst_switch_matrix_at_every_physical_ratio_whose_four_dimensional_reader_is_independent_of_all_stationary_time
