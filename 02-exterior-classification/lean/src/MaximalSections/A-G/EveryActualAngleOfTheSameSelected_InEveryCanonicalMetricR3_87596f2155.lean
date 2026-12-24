import C30RSeatEndsOneUniformPhysicalScaledComparisonTimeApertureOfTheActualOldGlobalProductOnEveryGenuineAngularRayOfItsAlreadyChosenZeroGravityGaussianCapR3
import C30RSeatEndsTheOriginalExtremeBlackHoleEndHasItsLiteralRankOneDeformedMetricModelAndUniformErrorsInEveryNativeCorotatingJetOnAllTimesAndTheWholePhysicalErnstParameterIntervalR5
import C30RSeatEndsTheActualUnscaledStationaryExtremeCylinderHasItsOwnTimelikePhysicalTimeMinusRadiusTimesDriftAtEveryAngularLaunchWithItsLiteralCubicErrorForTheEntireErnstFamilyR4

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge MeasureTheory
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- The actual fixed-alpha lines on the chosen original extreme
cap use the same angular flow and density. Their canonical
four-dimensional timelike margin is obtained on a single compact
cover of the unchanged physical angle, at all real times and all
Ernst parameters. No second near-horizon model or lapse is chosen. -/
theorem c30rTod5_the_same_registered_extreme_cap_owns_a_true_timelike_fixed_alpha_vertical_at_every_actual_angle_and_every_real_time
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[Nonempty ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(p₀:ℝ)(pp:0<p₀)
    (period:∀y∈c.val,F p₀ y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(n:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up p₀ ch D.P u V n 0)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(l:ℝ)(write:ℝ→↥c.val→M)
    (zero:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=write s y):
    letI:=ch
    let j:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • n y)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)(Γ:↥c.val→ℝ)
      (W:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D j write ch A Γ W Φ →
    ∃η>0,∃m>0,∀r∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,∀t:ℝ,∀y:↥c.val,
      ∃i:↥c.val,y∈(chartAt Ω i).source ∧
      let z:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
      let X:=originalChargedScaledCorotatingEvent j i Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X z (originalSharpExtremeTimeMinusDriftTangent r w)
      c30rGlobalSharpTensor Qe s (X z) v v≤ -m*r^2:=by
  classical
  letI:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  intro j A Γ W Φ complete
  obtain ⟨y,hy⟩:=c.property
  have cc:connectedComponent y=c.val:=hy
  have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 y
  letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cc ▸ geom.2.1)
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
  letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
  letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cc ▸ geom.2.2.1)
  letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Ω (M:=↥c.val)
  letI:MeasurableSpace ↥c.val:=borel _
  letI:BorelSpace ↥c.val:=⟨rfl⟩
  obtain ⟨Fr,K,δ₁,m₁,δ₁p,m₁p,cover,price⟩:=
    on_the_already_selected_material_and_angular_writers_of_the_same_actual_old_product_all_frozen_radial_slopes_in_one_interval_leave_its_scaled_genuine_clock_uniformly_timelike_on_every_whole_buffer_at_all_times
      N R c D up p₀ pp ⟨p₀,pp,period⟩ ch u V n model e l write A Γ W Φ complete zero 1 1
      (by norm_num) le_rfl
  obtain ⟨owns,gs,gp,pde,_,invP,rad,drift,sm,W₀,integral,grp,inv,iso,per,static,comm,wr⟩:=complete
  have ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,pS,_,_,_,_,_⟩:=model
    exact pS
  have ts:ContMDiff RModel RModel ∞ (orientedStationaryTime up):=by
    cases up
    · change ContMDiff RModel RModel ∞ (fun t:ℝ=>-t)
      exact contMDiff_id.neg
    · change ContMDiff RModel RModel ∞ (fun t:ℝ=>t)
      exact contMDiff_id
  have read:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×↥c.val=>D.P.eval (orientedStationaryTime up z.1) z.2):=
    ps.comp ((ts.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨tr,trS,_,_,error⟩:=
    the_genuine_extreme_end_of_the_original_metric_after_the_whole_Ernst_deformation_has_the_predicted_same_scaled_normal_form_and_sharp_angular_screen_with_uniform_all_order_errors_at_all_times
      N Qe qa qb qψ R c up ⟨p₀,pp,period⟩ p₀ pp D ch u V n model cycles
      A owns Γ gs gp pde rad W Φ drift sm W₀ integral grp inv iso per invP comm static
  let σ:=orientedStationaryTime up 1
  letI:Nonempty ↥Fr:=by
    let y:↥c.val:=Classical.choice (inferInstance : Nonempty ↥c.val)
    obtain ⟨i,hi,_⟩:=cover y
    exact ⟨⟨i,hi⟩⟩
  have localPrice (i:↥Fr):
      ∃δ>0,∃m>0,∀r∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀t:ℝ,∀y∈K i.val,
      let z:=originalChargedNativePhaseVector (t,r,(chartAt Ω i.val) y)
      let X:=originalChargedScaledCorotatingEvent j i.val Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i.val) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X z (originalSharpExtremeTimeMinusDriftTangent r w)
      c30rGlobalSharpTensor Qe s (X z) v v≤ -m*r^2:=by
    have I:=price i.val i.property
    let S:=(chartAt Ω i.val) '' K i.val
    obtain ⟨_,_,m,mp,δ,δp,strict⟩:=
      the_literal_unscaled_extreme_stationary_physical_time_minus_radius_times_its_original_angular_drift_has_the_actual_model_square_to_cubic_error_and_a_strict_quadratic_timelike_gap_at_all_times_over_the_whole_Ernst_interval
        Qe A owns Γ gs gp pde D.P.eval up read
        (fun y=>by
          have h:orientedStationaryTime up 0=0:=by cases up <;> norm_num [orientedStationaryTime]
          rw [h,D.P.zero]) tr trS Φ i.val S I.2.2.1 I.2.2.2.1 (error i.val)
    refine ⟨δ,δp,m,mp,?_⟩
    intro r rr s ss t y Y z X w v
    have ysrc:y∈(chartAt Ω i.val).source:=I.2.1 Y
    have ys:(chartAt Ω i.val) y∈S:=mem_image_of_mem _ Y
    have wi:=drift i.val y ysrc (I.2.2.2.1 ys)
    have paid:=(strict r rr s ss t ((chartAt Ω i.val) y) ys).2.2
    change c30rGlobalSharpTensor Qe s (X z) v v≤_
    dsimp only [v,w]
    rw [wi]
    exact paid
  choose δ δp m mp Hprice using localPrice
  let η:=(Finset.univ:Finset ↥Fr).inf' Finset.univ_nonempty δ
  let m₀:=(Finset.univ:Finset ↥Fr).inf' Finset.univ_nonempty m
  have ηp:0<η:=(Finset.lt_inf'_iff _).mpr (fun i _=>δp i)
  have m₀p:0<m₀:=(Finset.lt_inf'_iff _).mpr (fun i _=>mp i)
  refine ⟨η,ηp,m₀,m₀p,?_⟩
  intro r rr s ss t y
  obtain ⟨i,hi,hy⟩:=cover y
  let k:↥Fr:=⟨i,hi⟩
  have de:η≤δ k:=Finset.inf'_le _ (Finset.mem_univ k)
  have md:m₀≤m k:=Finset.inf'_le _ (Finset.mem_univ k)
  have r':r∈Ioo (0:ℝ) (δ k):=⟨rr.1,rr.2.trans_le de⟩
  refine ⟨i,(price i hi).2.1 hy,?_⟩
  exact (Hprice k r r' s ss t y hy).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg md) (sq_nonneg r))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_registered_extreme_cap_owns_a_true_timelike_fixed_alpha_vertical_at_every_actual_angle_and_every_real_time
