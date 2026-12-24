import C30RTod6TheActualNonstationaryPositiveRimFluxAndItsOwnHeightSourceGiveAllFourUniformHolderSlotsBeforeExtractingAMovingPhysicalComparisonCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "J" => ActualGraphFullJet
local notation "QJ" => ActualGraphParameterJet


private theorem tod6_one_compact_true_jet_norm_bounds_the_actual_derivative_on_its_original_open_ball
 {I:Type*}(K:Set J)(kc:IsCompact K)(z:V)(d:ℝ)(u:I→V→ℝ)
 (uc:∀a,ContDiffOn ℝ 1 (u a) (ball z d))
 (hit:∀a,MapsTo (actualGraphFullJetDisplay (u a)) (ball z d) K):
 ∃L:NNReal,∀a,LipschitzOnWith L (u a) (ball z d):=by
 classical
 have bounded:∃C:ℝ,0≤C ∧ ∀p∈K,‖p.2.2‖≤C:=by
   by_cases ne:K.Nonempty
   · have hc:Continuous (fun p:J=>p.2.2):=continuous_snd.comp continuous_snd
     obtain ⟨t,_,big⟩:=kc.exists_isMaxOn ne hc.norm.continuousOn
     exact ⟨‖t.2.2‖,norm_nonneg _,fun q hq=>big hq⟩
   · exact ⟨0,le_rfl,fun q hq=>(ne ⟨q,hq⟩).elim⟩
 obtain ⟨C,Cn,price⟩:=bounded
 let L:NNReal:=⟨C,Cn⟩
 refine ⟨L,fun a=>?_⟩
 have db(x:V)(hx:x∈ball z d):‖fderiv ℝ (u a) x‖≤C:=by
   have h:=price (actualGraphFullJetDisplay (u a) x) (hit a hx)
   change ‖horizonWrittenDualVector (fderiv ℝ (u a) x)‖≤C at h
   rwa [horizon_written_dual_vector_norm] at h
 have dif(x:V)(hx:x∈ball z d):DifferentiableAt ℝ (u a) x:=
   ((uc a).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
 exact (convex_ball z d).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ) dif (fun x hx=>show ‖fderiv ℝ (u a) x‖≤C from db x hx)

private theorem tod6_transfer_an_actual_local_scalar_holder_bound_to_an_equal_field
 {B:Set V}{u v:V→ℝ}{a M:ℝ}(q:EqOn u v B)(hv:ActualGraphLocalScalarHolderBound B a M v):
 ActualGraphLocalScalarHolderBound B a M u:=by
 refine ⟨?_,?_⟩
 · intro x hx
   rw [q hx]
   exact hv.1 x hx
 · intro x hx y hy
   rw [q hx,q hy]
   exact hv.2 x hx y hy

set_option maxHeartbeats 900000 in
/-- All data live on the *actual positive annulus*.  The compact first jet
already bounds the full Fréchet derivative there, by the physical Riesz
reading of its three slope entries.  A McShane extension is used solely
inside the proof of the interior estimate: every jet, source, test and the
four output fields agree with the original height in this same room. -/
theorem c30rTod6_the_local_positive_physical_weak_graph_and_its_actual_compact_jet_pay_the_four_Holder_bounds_of_that_very_height_and_slope_without_any_global_extension
 {I:Type*}(G:ℝ→Cov2)(U:Set (ℝ×E))(O:Opens QJ)
 (gS:∀i j,ContDiffOn ℝ ∞ (fun z:ℝ×E=>G z.1 z.2 i j) U)
 (gN:∀z∈U,(G z.1 z.2).det<0)(gSym:∀z∈U,(G z.1 z.2).transpose=G z.1 z.2)
 (gLor:∀z∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G z.1 z.2) v w=graphMinkowskiPair (A v) (A w))
 (EV:MapsTo actualGraphNativeFullJetParameterEvent O U)
 (pressure:∀p∈O,0<actualGraphNativeFullJetPressure (G p.1) p.2)
 (K:Set J)(kc:IsCompact K)(kv:Convex ℝ K)(KO:Icc (0:ℝ) 1 ×ˢ K⊆O)
 (s:I→ℝ)(sp:∀a,s a∈Icc (0:ℝ) 1)(u:I→V→ℝ)
 (z:V)(R d:ℝ)(rp:0<R)(r1:R≤1)(hd:3*R<d)
 (uc:∀a,ContDiffOn ℝ 1 (u a) (ball z d))
 (inK:∀a,MapsTo (actualGraphFullJetDisplay (u a)) (ball z d) K)
 (weak:∀a (φ:V→ℝ),ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
  (∫x,stationaryGraphWeakIntegrand
    (fun x i=>actualGraphVerticalFrozenJetFlux (G (s a)) i.succ (actualGraphFullJetDisplay (u a) x))
    (fun x=>actualGraphVerticalOriginalLowerSource (G (s a)) (actualGraphFullJetDisplay (u a) x)) φ x)=0):
 ∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧
 ∀a,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (u a) ∧
 ∀i:Ix3,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C (chartDirectional (endUnitAxis i) (u a)):=by

 classical
 obtain ⟨L,Lon⟩:=tod6_one_compact_true_jet_norm_bounds_the_actual_derivative_on_its_original_open_ball K kc z d u uc inK
 choose v vL agree using fun a=>(Lon a).extend_real
 let d₁:ℝ:=(3*R+d)/2
 have d₁d:d₁<d:=by dsimp only [d₁];linarith only [hd]
 have tight:3*R<d₁:=by dsimp only [d₁];linarith only [hd]
 let B:Opens V:=⟨ball z d,isOpen_ball⟩
 have inner:closedBall z d₁⊆ball z d:=closedBall_subset_ball d₁d
 have eg(a:I)(x:V)(hx:x∈ball z d):u a=ᶠ[𝓝 x]v a:=(isOpen_ball.eventually_mem hx).mono (fun y h=>agree a h)
 have sg(a:I)(x:V)(hx:x∈ball z d):
     actualGraphFullJetDisplay (u a) x=actualGraphFullJetDisplay (v a) x:=by
   unfold actualGraphFullJetDisplay
   rw [(eg a x hx).self_of_nhds,(eg a x hx).fderiv_eq]
 have hit(a:I):MapsTo (actualGraphFullJetDisplay (v a)) (closedBall z d₁) K:=by
   intro x hx
   rw [←sg a x (inner hx)]
   exact inK a (inner hx)
 have vC(a:I):ContDiffOn ℝ 1 (v a) B:=(uc a).congr (fun x hx=>(agree a hx).symm)
 have sameWeak(a:I)(φ:V→ℝ)(sm:ContDiff ℝ ∞ φ)(loc:tsupport φ⊆ball z d₁):
    (∫x,stationaryGraphWeakIntegrand
       (fun x i=>actualGraphVerticalFrozenJetFlux (G (s a)) i.succ (actualGraphFullJetDisplay (v a) x))
       (fun x=>actualGraphVerticalOriginalLowerSource (G (s a)) (actualGraphFullJetDisplay (v a) x)) φ x)=0:=by
   rw [←weak a φ sm (loc.trans (ball_subset_ball d₁d.le))]
   apply integral_congr_ae
   apply Filter.Eventually.of_forall
   intro x
   by_cases h:x∈ball z d
   · simp only [stationaryGraphWeakIntegrand,sg a x h]
   · have off:x∉tsupport φ:=fun hx=>h (ball_subset_ball d₁d.le (loc hx))
     simp [stationaryGraphWeakIntegrand,fderiv_of_notMem_tsupport ℝ off,image_eq_zero_of_notMem_tsupport off]
 obtain ⟨α,C,ap,al,Cp,all⟩:=c30rTod6_the_genuine_nonautonomous_tilted_graph_equation_supplies_its_own_common_four_Holder_slots_on_the_same_buffered_physical_rim
   G U O gS gN gSym gLor EV pressure K kc kv KO s sp v L vL z R d₁ rp r1 tight B inner vC hit sameWeak
 have small:ball z (R/2)⊆ball z d:=ball_subset_ball (by linarith only [hd,rp])
 refine ⟨α,C,ap,al,Cp,fun a=>⟨?_,?_⟩⟩
 · exact tod6_transfer_an_actual_local_scalar_holder_bound_to_an_equal_field (fun _ hx=>agree a (small hx)) (all a).1
 · intro i
   apply tod6_transfer_an_actual_local_scalar_holder_bound_to_an_equal_field _ ((all a).2 i)
   intro x hx
   exact congrArg (fun D:V→L[ℝ]ℝ=>D (endUnitAxis i)) (eg a x (small hx)).fderiv_eq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_local_positive_physical_weak_graph_and_its_actual_compact_jet_pay_the_four_Holder_bounds_of_that_very_height_and_slope_without_any_global_extension
