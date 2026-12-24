import C30RSeatEndsEveryActualInteriorEventOfTheSameADMElectrovacExteriorReadsItsOwnElectricMagneticAndCorrectedTwistPotentialsSmoothlyAndEveryPositiveMaterialAnchorInheritsTheSameThreeReadingsR2
import C30RTod6TheSameOrdinaryGaussianEndInBothTimeOrientationsSuppliesItsPhysicalBoostAndItsAngularVelocityOnTheWholeGenuinePositiveWriter
import C30RSeatEndsTheSameSignedStationaryGeneratorOnEachPhysicalDoubleNormalPatchRetainsBothExplicitOldBoostLegsAndItsOwnOriginalSmoothAngularVelocityR2
import C30RTod6TheSameActualFiniteSpacetimeWriterAndOneUndeformedImmersionGenerateAnOpenLorentzAndSmoothParameterSpaceForEveryOriginalNormalizedPositiveZoom
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

def c30rTod6GenuineTwoOpenPositiveAxes (O:Opens E):Opens E:=
 ⟨(O:Set E)∩({z:E|0<z 0}∩{z:E|0<z 1}),O.isOpen.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))⟩

/-- This is an ownership statement on the actual physical quadrant, not an arbitrary continuation of a four-vector or of the three scalar primitives through a missing event. -/
def C30RTod6TruePositiveErnstAndVelocityRoom (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(g:Cov2)(O:Opens E):Prop:=
 let U:=c30rTod6GenuineTwoOpenPositiveAxes O
 ∃v:E→E,(∀z∈U,PhysicalRegularAt X z ∧ X z∈H.outside ∧ g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ mfderiv STModel STModel X z (v z)=H.T (X z) ∧ c30rOriginalF H (X z)<1) ∧
 (∀j k:Ix4,ContDiffOn ℝ ∞ (fun z=>g z j k) U) ∧ ContDiffOn ℝ ∞ v O ∧
 ContDiffOn ℝ ∞ (Qe.a∘X) U ∧ ContDiffOn ℝ ∞ (Qe.b∘X) U ∧ ContDiffOn ℝ ∞ (Qe.ψ∘X) U

private theorem c30rTod6TheOneNormalizedZeroSlicePaysTheStrictOriginalFBoundAtEveryTrueExteriorEvent
 (N:RestActualOriginalPhysicalEndReceipt H τ)(gap:∀q:C30RBase H,c30rOriginalF H (N.product (0,q)).val<1)
 (x:M)(hx:x∈H.outside):c30rOriginalF H x<1:=by
 obtain ⟨⟨t,q⟩,ht⟩:=N.product.surjective (⟨x,hx⟩:H.actualOutsideOpen)
 have eqx:(N.product (t,q)).val=x:=congrArg Subtype.val ht
 rw [←eqx,N.flow t q]
 have inv:c30rOriginalF H (H.flow.eval t (N.product (0,q)).val)=c30rOriginalF H (N.product (0,q)).val:=
   congrArg Neg.neg (kn_actual_the_squared_stationary_norm_is_the_same_on_a_point_and_every_original_translated_representative H _ _)
 exact inv.trans_lt (gap q)

private theorem c30rTod6TheOriginalPhysicalHalfOfATrueSignedChartPaysItsOwnThreePrimitivesAndBoost
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
 (gap:∀q:C30RBase H,c30rOriginalF H (N.product (0,q)).val<1)
 (X:E→M)(g:Cov2)(v:E→E)(O:Opens E)(vs:ContDiffOn ℝ ∞ v O)
 (gs:∀j k:Ix4,ContDiffOn ℝ ∞ (fun z=>g z j k) O)
 (rows:∀z∈O,0<z 0→0<z 1→PhysicalRegularAt X z ∧ X z∈H.outside ∧ g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ mfderiv STModel STModel X z (v z)=H.T (X z)):
 C30RTod6TruePositiveErnstAndVelocityRoom Qe X g O:=by
 let U:=c30rTod6GenuineTwoOpenPositiveAxes O
 have raw(z:E)(hz:z∈U):=rows z hz.1 hz.2.1 hz.2.2
 have ps:=every_genuine_smooth_positive_material_anchor_keeps_all_three_actual_ADM_ernst_potentials_smooth H N X (U:Set E) (fun z hz=>(raw z hz).2.1) (fun z hz=>(raw z hz).1.1.contMDiffWithinAt)
 rw [qa,qb,qψ] at ps
 exact ⟨v,(fun z hz=>⟨(raw z hz).1,(raw z hz).2.1,(raw z hz).2.2.1,(raw z hz).2.2.2,c30rTod6TheOneNormalizedZeroSlicePaysTheStrictOriginalFBoundAtEveryTrueExteriorEvent N gap (X z) (raw z hz).2.1⟩),
   (fun j k=>(gs j k).mono (fun _ hx=>hx.1)),vs,ps⟩

/-- Every true marked mixed receiver has its own original undeformed tensor, its original boost and all three actual canonical scalars, on a genuine open wedge abutting the possibly absent two-axis centre. -/
theorem c30rTod6_each_marked_mixed_original_Rindler_receiver_produces_its_own_undeformed_native_Gram_and_smooth_true_generator_and_three_Ernst_rows_on_its_entire_positive_side
 {C:Type*}[TopologicalSpace C](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)(gap:∀q:C30RBase H,c30rOriginalF H (N.product (0,q)).val<1)
 (Y:Ω×C→M)(κ η:ℝ)(ep:0<η)(F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i):
 ∃O:Opens E,c30rTod5LiftArmScreen (A.θ i)∈O ∧ (O:Set E)⊆A.O ∧ C30RTod6TruePositiveErnstAndVelocityRoom Qe A.X A.g O:=by
 let θ:=A.θ
 let P:=fun w:ℝ×Ω=>θ (F (w.1,θ.symm w.2))
 let v:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
 obtain ⟨U,uo,center,sub,_,vs,phys⟩:=the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative H Y κ η ep F fc id₀ act i A
 let O:Opens E:=⟨U,uo⟩
 refine ⟨O,center,sub,c30rTod6TheOriginalPhysicalHalfOfATrueSignedChartPaysItsOwnThreePrimitivesAndBoost N Qe qa qb qψ gap A.X A.g v O vs (fun j k=>((A.smooth j k).1.mono sub)) ?_⟩
 intro z hz pa pb
 have r:=A.positive_room z (sub hz) pa pb
 exact ⟨r.1,r.2.1,r.2.2.2.1,phys z hz pa pb⟩

/-- The two signs of the ordinary normalized Gaussian both pay the identical source statement. The size restriction is only the domain of the actual old physical flight, not an imposed clock bound. -/
theorem c30rTod6_every_original_positive_ordinary_Gaussian_sign_supplies_its_undeformed_Gram_its_true_stationary_boost_and_its_own_smooth_Ernst_data_on_one_real_interior_quadrant
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)(gap:∀q:C30RBase H,c30rOriginalF H (N.product (0,q)).val<1)
 (J:ℝ→ℝ×C→M)(up:Bool)(κ T η:ℝ)(kp:0<κ)(ep:0<η)
 (P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(id₀:∀y,P (0,y)=y)
 (move:∀r∈Ioo (0:ℝ) η,∀t y s,J r (t+s,P (s,y))=H.flow.eval (orientedStationaryTime up s) (J r (t,y)))
 (i:C)(A:ActualNativeGaussianFermiWriter H J κ T i):
 ∃O:Opens E,c30rTod5LiftArmScreen ((chartAt Ω i) i)∈O ∧ (O:Set E)⊆A.O ∧
   C30RTod6TruePositiveErnstAndVelocityRoom Qe (actualArmSpacetimeRead J κ i) A.G O:=by
 let e:=chartAt Ω i
 let foot:E→Ω:=fun z=>(z 2,z 3)
 let rad:E→ℝ:=fun z=>κ*z 0*z 1/2
 have fc:Continuous foot:=(axisRead 2).continuous.prodMk (axisRead 3).continuous
 have rc:Continuous rad:=(((continuous_const (y:=κ)).mul (axisRead 0).continuous).mul (axisRead 1).continuous).div_const 2
 let O:Opens E:=⟨(A.O:Set E)∩(foot ⁻¹' e.target∩{z:E|rad z<η}),A.O.isOpen.inter ((e.open_target.preimage fc).inter (isOpen_lt rc continuous_const))⟩
 let X:=actualArmSpacetimeRead J κ i
 let B:=originalSignedAngularBoostInTheTrueMaterialPlane up κ P i
 let K:=genuineMaterialActionGenerator B
 have atC:c30rTod5LiftArmScreen (e i)∈O:=by
   refine ⟨A.center,?_,?_⟩
   · change ((c30rTod5LiftArmScreen (e i)) 2,(c30rTod5LiftArmScreen (e i)) 3)∈e.target
     simpa [c30rTod5LiftArmScreen,eAxis] using e.map_source (mem_chart_source Ω i)
   · simpa [rad,c30rTod5LiftArmScreen,eAxis] using ep
 have boost(x:E)(hx:x∈O):=the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part H J up κ kp.ne' P ps id₀ i x hx.2.1
 let U:=c30rTod6GenuineTwoOpenPositiveAxes O
 obtain ⟨ks,push⟩:=the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector H X B O U (fun x hx=>(boost x hx).1)
     (fun _ hx=>hx.1) (fun x hx=>(A.raw x hx.1.1 hx.2.1 hx.2.2).1.1) (fun x hx=>(boost x hx.1).2.1)
     (fun x hx=>(boost x hx.1).2.2 hx.2.1 hx.2.2 (fun s=>move (rad x) ⟨div_pos (mul_pos (mul_pos kp hx.2.1) hx.2.2) (by norm_num),hx.1.2.2⟩ _ _ s))
 refine ⟨O,atC,(fun _ h=>h.1),c30rTod6TheOriginalPhysicalHalfOfATrueSignedChartPaysItsOwnThreePrimitivesAndBoost N Qe qa qb qψ gap X A.G K O ks (fun j k=>(A.differentiable j k).1.mono (fun _ h=>h.1)) ?_⟩
 intro z hz pa pb
 have r:=A.raw z hz.1 pa pb
 exact ⟨r.1,r.2.1,r.2.2.1,push z ⟨hz,pa,pb⟩⟩

/-- Consequently the open real parameter extension needed when extracting a moving limit is a consequence of the *old* stationary material readings; separately supplying the generator, three potentials and their derivative prices is unnecessary. -/
theorem c30rTod6_the_same_ordinary_or_mixed_true_quadrant_produces_its_open_deformed_parameter_chamber_without_any_externally_supplied_Ernst_functions_or_smooth_velocity
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(g:Cov2)(O:Opens E)(own:C30RTod6TruePositiveErnstAndVelocityRoom Qe X g O)
 (μ ν κ ε:ℝ)(y:Ω)(Z:Opens E):
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s) μ ν κ ε y
 MapsTo f Z (c30rTod6GenuineTwoOpenPositiveAxes O)→(∀z∈Z,IsUnit (G 1 z).det)→
 ∃W:Opens (ℝ×E), (Icc (0:ℝ) 1)×ˢ(Z:Set E)⊆W ∧ (W:Set (ℝ×E))⊆(univ:Set ℝ)×ˢ(Z:Set E) ∧
 (∀i j:Ix4,ContDiffOn ℝ ∞ (fun t:ℝ×E=>G t.1 t.2 i j) W) ∧
 ∀t∈W,(G t.1 t.2).det<0 ∧ (G t.1 t.2).transpose=G t.1 t.2 ∧
  ∃L:E≃L[ℝ]E,∀u v,chartB (G t.1) t.2 u v=graphMinkowskiPair (L u) (L v):=by
 obtain ⟨v,rows,gs,vs,as_,bs,ps⟩:=own
 exact c30rTod6_each_original_undeformed_positive_end_immersion_produces_one_open_joint_smooth_and_Lorentz_normalized_four_metric_room_containing_both_physical_endpoints Qe X (c30rTod6GenuineTwoOpenPositiveAxes O) g v (Qe.a∘X) (Qe.b∘X) (Qe.ψ∘X)
  (fun z hz=>(rows z hz).2.2.1) (fun z hz=>(rows z hz).2.2.2.1) (fun _ _=>⟨rfl,rfl,rfl⟩) gs (vs.mono (fun _ hx=>hx.1)) as_ bs ps (fun z hz=>(rows z hz).2.2.2.2) μ ν κ ε y Z
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_marked_mixed_original_Rindler_receiver_produces_its_own_undeformed_native_Gram_and_smooth_true_generator_and_three_Ernst_rows_on_its_entire_positive_side
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_original_positive_ordinary_Gaussian_sign_supplies_its_undeformed_Gram_its_true_stationary_boost_and_its_own_smooth_Ernst_data_on_one_real_interior_quadrant
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_ordinary_or_mixed_true_quadrant_produces_its_open_deformed_parameter_chamber_without_any_externally_supplied_Ernst_functions_or_smooth_velocity
