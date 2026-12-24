import C30RTod5ThePhysicalDegenerateCanonicalModelKeepsItsTrueNegativeDriftDirectionJointlyOnEveryPositiveRatioR2
import C30RSeatEndsTheOriginalDegenerateCanonicalSharpScreenHasZeroGenuineAngularDivergenceAndItsPhysicalStationaryHorizontalSectionsHaveZeroMeanCurvatureAtEveryParameterR4
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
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

theorem c30rTod5_the_actual_original_extreme_gaussian_launch_owns_its_true_compensated_time_and_full_canonical_tensor_jointly_at_every_positive_ratio
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P (orientedStationaryTime up z.1) z.2))
 (p0:∀y,P (orientedStationaryTime up 0) y=y)
 (horizon:C→(ℝ×(ℝ×ℝ)))(hm:ContMDiff PC 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ horizon)
 (i:C)(s r:ℝ)(y:Ω)(ss:s∈Icc (0:ℝ) 1)(rp:0<r)(live:y∈Metric.ball (chartAt Ω i i) (A i).d):
 let z:=fun (w:ℝ×Ω)=>originalChargedNativePhaseVector (0,w.1,w.2)
 let M:ℝ×ℝ×Ω→Matrix Ix4 Ix4 ℝ:=fun v=>originalSharpExtremePhysicalLimit A Γ horizon P up i v.1 (z v.2)
 let C:ℝ×ℝ×Ω→E:=fun v=>c30rTod5CanonicalTravelSlots.symm
   (1,0,(-v.2.1) • chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm) v.2.2)
 ContinuousAt M (s,r,y) ∧ ContinuousAt C (s,r,y) ∧
   actualFillingPair4 (M (s,r,y)) (C (s,r,y)) (C (s,r,y))<0:=by
 intro z M C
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
 let W' := fun (v:ℝ×ℝ×Ω)=>W v.2.2
 let X' := fun (v:ℝ×ℝ×Ω)=>v.2.1
 have WC:ContinuousAt W' (s,r,y):=by
   change ContinuousAt (W∘(fun x:ℝ×ℝ×Ω=>x.2.2)) (s,r,y)
   exact ContinuousAt.comp (f:=fun x:ℝ×ℝ×Ω=>x.2.2) (g:=W)
     (x:=(s,r,y)) wm.continuousAt continuous_snd.snd.continuousAt
 have RC:ContinuousAt X' (s,r,y):=continuous_snd.fst.continuousAt
 have VC:ContinuousAt C (s,r,y):=
   c30rTod5CanonicalTravelSlots.symm.continuous.continuousAt.comp
     (continuousAt_const.prodMk (continuousAt_const.prodMk (RC.neg.smul WC)))
 let N:=fun (v:ℝ×ℝ×Ω)(a b:Ix4)=>originalExtremeSharpHorizonSlot (g v.2.2) (Γ (e.symm v.2.2))
   v.2.1 (W v.2.2) (V v.2.2) v.1 (pot v.2.2).1 (pot v.2.2).2.1 (pot v.2.2).2.2 a b
 have eq : M=N:=by
   funext v a b
   have yv:chargedGaussianAngleProjection (z v.2)=v.2.2:=by
     ext <;>simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
   have rv:axisRead 1 (z v.2)=v.2.1:=by
     simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
   dsimp only [M,originalSharpExtremePhysicalLimit]
   rw [yv,rv]
   rfl
 have yd : ContDiffAt ℝ ∞ (fun v:ℝ×ℝ×Ω=>v.2.2) (s,r,y):=contDiffAt_snd.comp _ contDiffAt_snd
 have lift {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (q:Ω→F)
     (qh:ContDiffAt ℝ ∞ q y):ContDiffAt ℝ ∞ (fun v:ℝ×ℝ×Ω=>q v.2.2) (s,r,y):=by
   change ContDiffAt ℝ ∞ (q∘(fun v:ℝ×ℝ×Ω=>v.2.2)) (s,r,y)
   exact qh.comp (s,r,y) yd
 have model:=c30rTod5_the_literal_degenerate_canonical_model_at_every_positive_genuine_ratio_is_jointly_continuous_and_its_compensated_time_is_strictly_timelike
   (fun v:ℝ×ℝ×Ω=>g v.2.2) (fun v:ℝ×ℝ×Ω=>V v.2.2) (fun v:ℝ×ℝ×Ω=>W v.2.2)
   (fun v:ℝ×ℝ×Ω=>(pot v.2.2).1) (fun v:ℝ×ℝ×Ω=>(pot v.2.2).2.1)
   (fun v:ℝ×ℝ×Ω=>(pot v.2.2).2.2) (fun v:ℝ×ℝ×Ω=>Γ (e.symm v.2.2)) (s,r,y) ss
   (lift g gm) (lift V vm) (lift W wm) (lift (fun x=>(pot x).1) pm.fst)
   (lift (fun x=>(pot x).2.1) pm.snd.fst) (lift (fun x=>(pot x).2.2) pm.snd.snd)
   (lift (Γ∘e.symm) Γm) (gp _) rp pos
 rw [eq]
 exact ⟨model.1,VC,model.2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_actual_original_extreme_gaussian_launch_owns_its_true_compensated_time_and_full_canonical_tensor_jointly_at_every_positive_ratio
