import C30RSeatEndsAReceivingPhysicalGaussianChartOnlyNeedsTheActualSmallRadiusAndItsOwnLocalPhaseIntervalToControlAllJetsOfTheSameMetricAndFaradayTensorInTheTrueMovingAngleR2
import C30RSeatEndsTheFiniteGenuineReceivingPatchesOverTheWholeCompactAngularPhaseIntervalControlEveryAnnularWordOfOnePhysicalMetricOrFaradayErrorWithoutAFixedReceivingChart
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix WedgeEdge Tod4 Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "X₄" => SpaceTimeModel

/-- Compactness is in phase and launch variables. The receiving chart,
radial threshold and all error constants are allowed to change with the
point. No single angular chart is assumed to cover the material flow. -/
theorem the_actual_tensor_on_a_fixed_material_annulus_has_a_single_uniform_linear_jet_price_when_each_genuine_local_receiver_reads_the_original_tensor_and_one_common_model
 (J:Set ℝ)(K:Set X₄)(jc:IsCompact J)(kc:IsCompact K)(f:ℝ→ℝ)(phase:∀ε>0,f ε∈J)
 (g:ℝ→Cov2)(h:Cov2)
 (rooms:∀p∈J×ˢK,∃(O:Set (ℝ×X₄))(V:Set X₄)(Ψ:ℝ×X₄→X₄)(G:ℝ→Cov2)(H:Cov2)(η:ℝ),
 IsOpen O ∧ p∈O ∧ IsOpen V ∧ 0<η ∧ ContDiffOn ℝ ∞ Ψ O ∧ MapsTo Ψ O V ∧
 (∀i j ε,ε∈Ioo (0:ℝ) η→ContDiffOn ℝ ∞ (fun z=>G ε z i j) V) ∧
 (∀i j,ContDiffOn ℝ ∞ (fun z=>H z i j) V) ∧
 (∀L:Set X₄,IsCompact L→L⊆V→∀i j (I:List Ix4),∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈L,
   |gncActualOrdinaryWord I (fun w=>G ε w i j-H w i j) z|≤B*ε) ∧
 (∀ε∈Ioo (0:ℝ) η,∀z,(f ε,z)∈O→g ε z=actualCoordinatePull (fun w=>Ψ (f ε,w)) (G ε) z) ∧
 (∀q∈O,h q.2=actualCoordinatePull (fun w=>Ψ (q.1,w)) H q.2)):
 ∃η>0,∀i j:Ix4,∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
 |gncActualOrdinaryWord I (fun w=>g ε w i j-h w i j) z|≤B*ε:=by
 classical
 apply genuinely_local_uniform_prices_over_every_compact_representative_and_launch_point_give_one_linear_bound_for_every_fixed_angular_and_radial_word_of_the_actual_annular_error J K jc kc f phase g h
 intro p hp
 obtain ⟨O,V,Ψ,G,H,η,oo,oh,vo,pp,sp,im,gs,hs,raw,actual,model⟩:=rooms p hp
 obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (oo.mem_nhds oh)
 let I₀:=Metric.closedBall p.1 (δ/2);let U:=Metric.ball p.2 (δ/2)
 let K₀:=Metric.closedBall p.2 (δ/4)
 let L:=Ψ '' (I₀×ˢK₀)
 have ic:IsCompact I₀:=isCompact_closedBall _ _
 have k0:IsCompact K₀:=isCompact_closedBall _ _
 have jp:p.1∈I₀:=Metric.mem_closedBall_self (by positivity)
 have ku:K₀⊆U:=Metric.closedBall_subset_ball (by linarith)
 have box:I₀×ˢU⊆O:=by
   rintro ⟨t,z⟩ ⟨ht,hz⟩
   apply ball
   change max (dist t p.1) (dist z p.2)<δ
   exact max_lt (by have h:=Metric.mem_closedBall.mp ht;linarith) (by have h:=Metric.mem_ball.mp hz;linarith)
 have incl:I₀×ˢK₀⊆O:=fun y hy=>box ⟨hy.1,ku hy.2⟩
 have lc:IsCompact L:=(ic.prod k0).image_of_continuousOn (sp.continuousOn.mono incl)
 have lr:L⊆V:=by rintro z ⟨x,hx,rfl⟩;exact im (incl hx)
 let W:=Metric.ball p.1 (δ/2) ×ˢ Metric.ball p.2 (δ/4)
 have wb:W⊆I₀×ˢK₀:=fun z h=>⟨Metric.ball_subset_closedBall h.1,Metric.ball_subset_closedBall h.2⟩
 refine ⟨W,Metric.isOpen_ball.prod Metric.isOpen_ball,⟨Metric.mem_ball_self (by positivity),Metric.mem_ball_self (by positivity)⟩,η,pp,?_⟩
 intro i j I
 obtain ⟨B,Bp,bd⟩:=a_true_local_receiving_phase_box_preserves_the_full_covariant_tensor_price_at_the_original_small_parameter_whenever_that_box_is_visited
  Ψ O U V K₀ L I₀ oo Metric.isOpen_ball vo ku ic ⟨p.1,jp⟩ k0 box sp f η pp
  (fun s hs z hz=>im (box ⟨hs,hz⟩)) (fun s hs z hz=>mem_image_of_mem Ψ (show (s,z)∈I₀×ˢK₀ from ⟨hs,hz⟩))
  G H gs hs (raw L lc lr) i j I
 refine ⟨B,Bp,?_⟩
 intro ε ep z _ hz
 obtain ⟨sf,hk⟩:=wb hz
 let F:=fun w:X₄=>Ψ (f ε,w)
 have eq:EqOn (fun w=>g ε w i j-h w i j)
   (fun w=>actualCoordinatePull F (G ε) w i j-actualCoordinatePull F H w i j) U:=by
   intro w hw
   have hh:(f ε,w)∈O:=box ⟨sf,hw⟩
   exact congrArg₂ (fun a b:Matrix Ix4 Ix4 ℝ=>a i j-b i j) (actual ε ep w hh) (model _ hh)
 rw [actualNH_native_word_agrees_on_the_same_open_room U Metric.isOpen_ball I _ _ eq (ku hk)]
 exact bd ε ep sf z hk
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_tensor_on_a_fixed_material_annulus_has_a_single_uniform_linear_jet_price_when_each_genuine_local_receiver_reads_the_original_tensor_and_one_common_model
