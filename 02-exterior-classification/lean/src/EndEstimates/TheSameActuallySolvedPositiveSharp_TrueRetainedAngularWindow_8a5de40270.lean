import C30RTod6ThePhysicalCorotatingPositiveFiniteCutOfEachActualSharpCompactSolutionHasItsUniqueWholeBoundedHeightInTheSameUncutMaterialClock
import C30RTod6TheUniqueBoundedHeightOnEveryActualUncutPositiveFiniteFillingIsJointlySmoothInItsOwnFullCorotatingWindowWithoutPresupposingContinuityOfTheRoof
import C30RTod6TheActualFinitePhysicalCapSuppliesItsSignedCorotatingTimelikeVelocityAndJointSmoothAbsoluteTimeChartForEveryLatePositiveFiberOfTheOriginalSharpDouble
import C30RTod5TheActualTwoWaySharpFillingPathsPayTheSameNormalizedGraphHeightWithoutOldTemporalityR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric ContinuousLinearMap TopologicalSpace Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
variable {M S:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace E M][IsManifold STModel ∞ M][TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
local notation "Q" => C30RBase H

/-- The true angular receiving chart crosses any number of original spatial
charts of a given compact solution. Its smooth bounded clock is read from
that solution's actual positive events. Uniform time bounds use only paths
to those retained events and one true timelike reference; no uniform global
sup norm of solutions on changing compact fillings, paths to artificial
caps, or causal core lapse estimate are required. -/
theorem c30rTod6_on_every_actual_positive_sharp_double_the_original_unchanged_finite_cap_carries_one_jointly_smooth_material_graph_whose_clock_is_priced_only_by_the_real_two_way_paths_to_its_retained_events
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:OpenPartialHomeomorph Q (ℝ×C))(a l κ:ℝ)(kp:0<κ)(target:e.target=Ioi a×ˢ(univ:Set C))
 (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(phase:C30RTod5ActualCommonCapAngularPhase X)
 (travel:C30RTod5ActualOldInnerPhysicalTravel N e l κ X phase)
 (gap:∀q:Q,c30rOriginalF H (N.product (0,q)).val<1):
 letI:=H.actualOrbitChartedSpace
 ContMDiffOn PC CutModel ∞ e.symm e.target →
 ∃b:ℝ,a<b ∧ l<b ∧
 ∀(K:Set Q)(d:K→ℝ)[T2Space (ActualFillingDouble d)][ChartedSpace V (ActualFillingDouble d)]
   [IsManifold CutModel ∞ (ActualFillingDouble d)][PreconnectedSpace (ActualFillingDouble d)]
 (A:ActualSpatialMetricAtlas (ActualFillingDouble d))(F:C30RTod5ActualSameFillingSharpFamily A)
 (P:OpenPartialHomeomorph Q (ActualFillingDouble d))(keep:P.source⊆K)
 (copy:∀q (h:q∈P.source),P q=actualFillingDoubleIncl d true ⟨q,keep h⟩)
 (s σ:ℝ)(hs:s∈Icc (0:ℝ) 1)(ss:σ^2=1)(u:ActualFillingDouble d→ᵇℝ)
 (Creg:∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
 (adm:(F.nativeSharp s).pressureAdmissible 0 u)(zero:actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0)
 (Lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L v) (L w))
 (dir:C30RTod5PhysicalFutureAffineColumn A F s)
 (initial:∃p:ActualFillingDouble d,let y:=A.chart p p;let G:=(F.nativeSharp s).metricAt 0 p;let z:=actualFillingNativeADMRead p y
     let W:=actualAxisRepack.symm ((1:ℝ),dir.v p y)
     chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
 (ref:ActualFillingDouble d)(norm:u ref=0)(B:ℝ)(U:Opens V)(depth:V→ℝ)(angle:V→C),
 (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
   let h:=extChartAt CutModel p
   P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=h y ∧ ∀t':ℝ,
   (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t',h y))=c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t',h y)))→
 (∀x∈U,b<depth x ∧ ContDiffAt ℝ ∞ depth x ∧ ContMDiffAt 𝓘(ℝ,V) I₂ ∞ angle x)→
 (∀x∈U,∀y:C,(depth x,y)∈e.target ∧ e.symm (depth x,y)∈P.source)→
 (∀x∈U,∀y:C,let p:=P (e.symm (depth x,y))
     C30RTod5TrueSharpFilledTimelikeChain A F s dir (-B,ref) (0,p) ∧
     C30RTod5TrueSharpFilledTimelikeChain A F s dir (0,p) (B,ref))→
 let act:=c30rTod6NativeFiniteClockPhase phase.action phase.ang σ
 let q:=fun (x:V)(t:ℝ)=>e.symm (depth x,act.eval (-t) (angle x))
 let Y:=fun (x:V)(t:ℝ)=>(N.product (σ*t,q x t)).val
 ∃h:V→ℝ,ContDiffOn ℝ ∞ h U ∧ ∀x∈U,|h x|≤B ∧
  (∀t:ℝ,σ*t=u (P (q x t)) ↔ t=h x) ∧
  ∃hit:q x (h x)∈K,let p:=actualFillingDoubleIncl d true ⟨q x (h x),hit⟩
    σ*h x=u p ∧ Y x (h x)=(N.product (u p,q x (h x))).val:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es
 obtain ⟨b,ab,lb,all⟩:=c30rTod6_the_same_selected_original_positive_cap_supplies_the_genuine_physical_timelike_columns_and_full_smooth_material_chart_for_both_true_time_signs_at_all_real_times N e a l κ kp target X phase travel gap es
 refine ⟨b,ab,lb,?_⟩
 intro K d _ _ _ _ A F P keep copy s σ hs ss u Creg adm zero Lor dir initial ref norm B U depth angle reg geometry collar paths act q Y
 obtain ⟨as_,physical,joint⟩:=all σ ss
 have native(p:ActualFillingDouble d)(y:V)(hy:y∈(A.chart p).target):∃L:E≃L[ℝ]E,∀v w,chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w):=by
   obtain ⟨L,g⟩:=Lor p y hy;refine ⟨L,?_⟩;intro v w
   let G:=(F.nativeSharp s).metricAt 0 p
   let z:=actualFillingNativeADMRead p y
   have swap:actualFillingPair4 (G z) w v=chartB G z v w:=by
     rw [actualFillingPair4,chartB_eval];apply Finset.sum_congr rfl;intro i _
     rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro k _;ring
   change chartB G z v w=_
   rw [←swap]
   change actualFillingPair4 ((F.nativeSharp s).metricAt 0 p (actualFillingNativeADMRead p y)) w v=_
   rw [F.nativeSharpReadsAllOriginalMetricSlots,g]
   simp only [graphMinkowskiPair,mul_comm]
 have pf(x:V)(hx:x∈U):Continuous (fun t:ℝ=>act.eval (-t) (angle x)):=
   (as_.comp (contMDiff_id.neg.prodMk contMDiff_const)).continuous
 have allm(x:V)(hx:x∈U)(t:ℝ):MDifferentiableAt RModel CutModel (q x) t ∧
     c30rOriginalF H (Y x t)<1 ∧ H.g (Y x t) (velocity (Y x) t) (velocity (Y x) t)<0:=by
   obtain ⟨smooth,tim⟩:=physical (depth x) (geometry x hx).1 (angle x)
   exact ⟨smooth.mdifferentiableAt (by simp),tim t⟩
 obtain ⟨h,hit⟩:=c30rTod6_the_literal_positive_copy_of_every_actual_sharp_native_solution_has_one_unique_bounded_time_graph_on_the_entire_material_angular_window_of_the_same_original_positive_end N Qe K d A (F.nativeSharp s) P keep copy s 0 ‖u‖ σ hs ss u le_rfl Creg adm zero native (U:Set V) e act depth angle reg pf collar (fun x hx t _=>allm x hx t)
 let q':=fun z:V×ℝ=>q z.1 z.2
 have smooth:ContDiffOn ℝ ∞ h U:=by
   apply c30rTod6_the_own_unique_true_fiber_height_of_the_original_solved_sharp_double_is_jointly_smooth_on_the_entire_genuine_receiving_window_once_its_original_physical_velocity_is_timelike N Qe A (F.nativeSharp s) P s 0 σ hs u Creg adm zero native U q' h reg (fun x hx=>(hit x hx).2.1)
   intro x hx
   obtain ⟨past,ds,angs⟩:=geometry x hx
   exact ⟨(collar x hx _).2,joint depth angle x (h x) past ds angs,(allm x hx (h x)).2⟩
 have C₂(p:ActualFillingDouble d):ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target:=(Creg p).of_le (by simp)
 have price:=c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph A F s dir u C₂ adm Lor initial
 let T:=fun z:ℝ×ActualFillingDouble d=>z.1-u z.2
 have mono {v w:ℝ×ActualFillingDouble d}(chain:C30RTod5TrueSharpFilledTimelikeChain A F s dir v w):T v≤T w:=by
   induction chain with
   | refl => rfl
   | tail _ edge ih =>
     obtain ⟨edge⟩:=edge
     exact ih.trans (c30rTod5_the_actual_sharp_graph_clock_is_monotone_on_one_true_filled_timed_piece A F s dir u u.continuous C₂ price edge)
 refine ⟨h,smooth,?_⟩;intro x hx
 obtain ⟨_,uniq,event⟩:=hit x hx
 refine ⟨?_,uniq,event⟩
 have clock:= (uniq (h x)).2 rfl
 obtain ⟨go,back⟩:=paths x hx (act.eval (-(h x)) (angle x))
 have G:=mono go;have H₀:=mono back
 change -B-u ref≤0-u (P (q x (h x))) at G
 change 0-u (P (q x (h x)))≤B-u ref at H₀
 have absσ:|σ|=1:=by
   have p:(σ-1)*(σ+1)=0:=by nlinarith
   rcases mul_eq_zero.mp p with g|g
   · rw [show σ=1 by linarith,abs_one]
   · rw [show σ= -1 by linarith,abs_neg,abs_one]
 have bd:|u (P (q x (h x)))|≤B:=abs_le.mpr ⟨by linarith only [G,H₀,norm],by linarith only [G,H₀,norm]⟩
 change σ*h x=u (P (q x (h x))) at clock
 calc
   |h x|=|σ*(h x)|:=by rw [abs_mul,absσ,one_mul]
   _=|u (P (q x (h x)))|:=congrArg abs clock
   _≤B:=bd

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_on_every_actual_positive_sharp_double_the_original_unchanged_finite_cap_carries_one_jointly_smooth_material_graph_whose_clock_is_priced_only_by_the_real_two_way_paths_to_its_retained_events
