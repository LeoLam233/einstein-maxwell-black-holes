import C30RSeatEndsAnActualCompactFamilyOfCorotatingReceivingRoomsPreservesEveryLinearJetPriceOfALiteralPhysicalScalarWithoutAnyDerivativeOfItsLogarithmicScalePhaseR2
import C30RSeatEndsAReceivingPhysicalGaussianChartOnlyNeedsTheActualSmallRadiusAndItsOwnLocalPhaseIntervalToControlAllJetsOfTheSameMetricAndFaradayTensorInTheTrueMovingAngleR2
import C30RSeatEndsTheFiniteGenuineReceivingPatchesOverTheWholeCompactAngularPhaseIntervalControlEveryAnnularWordOfOnePhysicalMetricOrFaradayErrorWithoutAFixedReceivingChart
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix WedgeEdge Tod4 Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "X₄" => SpaceTimeModel

/-- The real angular charts at the launch point and its image need not be
the same chart. This controls scalar functions of the actual spacetime
point; no tensor Jacobians are inserted into these potentials. -/
theorem a_finite_cover_of_true_local_transfer_rooms_for_the_same_original_scalar_gives_the_uniform_full_linear_jet_price_on_the_actual_corotating_annulus
 (J:Set ℝ)(K:Set X₄)(jc:IsCompact J)(kc:IsCompact K)(f:ℝ→ℝ)(phase:∀ε>0,f ε∈J)
 (g:ℝ→X₄→ℝ)(h:X₄→ℝ)
 (rooms:∀p∈J×ˢK,∃(O:Set (ℝ×X₄))(V:Set X₄)(Ψ:ℝ×X₄→X₄)(G:ℝ→X₄→ℝ)(H:X₄→ℝ)(η:ℝ),
 IsOpen O ∧ p∈O ∧ IsOpen V ∧ 0<η ∧ ContDiffOn ℝ ∞ Ψ O ∧ MapsTo Ψ O V ∧
 (∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (G ε) V) ∧ ContDiffOn ℝ ∞ H V ∧
 (∀L:Set X₄,IsCompact L→L⊆V→∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈L,
   |gncActualOrdinaryWord I (fun w=>G ε w-H w) z|≤B*ε) ∧
 (∀ε∈Ioo (0:ℝ) η,∀z,(f ε,z)∈O→g ε z=G ε (Ψ (f ε,z))) ∧ (∀q∈O,h q.2=H (Ψ q))):
 ∃η>0,∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,|gncActualOrdinaryWord I (fun w=>g ε w-h w) z|≤B*ε:=by
 classical
 have inroom:∀p∈J×ˢK,∃O':Set (ℝ×X₄),IsOpen O' ∧ p∈O' ∧ ∃η>0,∀I:List Ix4,
      ∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,(f ε,z)∈O'→|gncActualOrdinaryWord I (fun w=>g ε w-h w) z|≤B*ε:=by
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
   intro I
   obtain ⟨B,Bp,bd⟩:=a_bounded_phase_recut_of_the_same_true_material_annulus_preserves_a_scalar_all_order_linear_remainder_on_its_actual_compact_foot
      Ψ O U V K₀ L I₀ oo Metric.isOpen_ball vo ku ic ⟨p.1,jp⟩ k0 box sp f η pp
      (fun s hs z hz=>im (box ⟨hs,hz⟩)) (fun s hs z hz=>mem_image_of_mem Ψ (show (s,z)∈I₀×ˢK₀ from ⟨hs,hz⟩))
      (fun ε w=>G ε w-H w) (fun ε hε=>(gs ε hε).sub hs) (raw L lc lr) I
   refine ⟨B,Bp,?_⟩
   intro ε ep z _ hz
   obtain ⟨sf,hk⟩:=wb hz
   have eq:EqOn (fun w=>g ε w-h w) (fun w=>G ε (Ψ (f ε,w))-H (Ψ (f ε,w))) U:=by
     intro w hw
     have hh:(f ε,w)∈O:=box ⟨sf,hw⟩
     exact congrArg₂ (fun a b:ℝ=>a-b) (actual ε ep w hh) (model _ hh)
   rw [actualNH_native_word_agrees_on_the_same_open_room U Metric.isOpen_ball I _ _ eq (ku hk)]
   exact bd ε ep sf z hk
 let G':ℝ→Cov2:=fun ε z _ _=>g ε z
 let H':Cov2:=fun z _ _=>h z
 have data:∀p∈J×ˢK,∃O':Set (ℝ×X₄),IsOpen O' ∧ p∈O' ∧ ∃η>0,∀i j:Ix4,∀I:List Ix4,
   ∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,(f ε,z)∈O'→|gncActualOrdinaryWord I (fun w=>G' ε w i j-H' w i j) z|≤B*ε:=by
     intro p hp
     obtain ⟨V,vo,hv,η,pp,hr⟩:=inroom p hp
     exact ⟨V,vo,hv,η,pp,fun _ _=>hr⟩
 obtain ⟨η,pp,all⟩:=genuinely_local_uniform_prices_over_every_compact_representative_and_launch_point_give_one_linear_bound_for_every_fixed_angular_and_radial_word_of_the_actual_annular_error J K jc kc f phase G' H' data
 exact ⟨η,pp,all 0 0⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_finite_cover_of_true_local_transfer_rooms_for_the_same_original_scalar_gives_the_uniform_full_linear_jet_price_on_the_actual_corotating_annulus
