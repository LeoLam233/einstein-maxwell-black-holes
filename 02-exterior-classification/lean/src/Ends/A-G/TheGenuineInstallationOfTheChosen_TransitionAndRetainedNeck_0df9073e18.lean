import C30RSeatEndsEveryOriginalPointFromTheFirstClosedThresholdThroughTheRetainedEndAndTheFixedReferenceRimPaysBothOldSolverCurvaturesForOneActualRoundedHeightR4
import C30RSeatEndsTheSameInstalledEndCapThroughItsActualNamedPhysicalAngleWritesAllFourIntrinsicCoefficientsOnTheWholeReceivingRoomBeforeAnyPowerTestR4
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [Finite I][Fintype (Option I)] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local instance c30rActualOrbitOldInstalled2226 : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
local notation "Idx" => Option I
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "S₁" => ({(1:ℝ)}:Set ℝ)



set_option maxHeartbeats 0 in
theorem the_single_original_installation_of_this_chosen_physical_cap_gives_the_same_actual_old_solver_graph_all_five_tests_on_every_noncap_point_up_to_its_fixed_rim_without_assuming_an_extra_core_read_or_an_angular_slot_equation
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(i:I)(κ:ℝ):
 letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
 letI(k:I):ChartedSpace Ω (Y k):=B.ch (some k)
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 ∀(X:∀k:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y k)),
 EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N Qe B i κ 1 (1/2) (decide (κ=0)) (X i)→
 EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N Qe B.log (some i) 1 (1/2) (decide (κ=0))→
 ∃rMax>0,∀r₀∈Ioc (0:ℝ) rMax,∃εMax>0,
∀(c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ){φ:Idx→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)
 (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(tag:R.label=Sigma.fst)
 (P:C30RTod5OriginalAngularCapSeed R S₁)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
 (installed:∀q,W.model q=P.producesIntrinsicCaps.writtenModel q)
 (scale:P.scale (some i)=c30rTod5OriginalRatioScale false (c (some i)))
 (kind:P.kind (some i)=if decide (κ=0) then .degenerate else .nondegenerate)
 (grav:P.κ (some i)=κ)(clock:P.timeUnits (some i)=1)
 (radial:∀s,p (some i) s=P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (some i)))))
 (lo:R.lo (some i)=P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4)
 (hi:R.hi (some i)=3*P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4)
 (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
 (field:∀k:I,∀s y,G.Γ (some k) s y=(X k).Γ y ∧ G.γ (some k) s y=(X k).γ y ∧ G.Yfield (some k) s y=(X k).Y y ∧ G.Wfield (some k) s y=(X k).W y)
 (cap:∀j z,P.Γ j z=G.capGamma B.angle j z ∧ P.γ j z=G.capScreen B.angle j z ∧ P.Y j z=G.capY B.angle j z ∧ P.W j z=G.capW B.angle j z)
 (side:R.side (some i)=Subtype.val ⁻¹' (B.log (some i)).source)
 (realGap:φ (some i)=fun s=>P.gapUnits (some i)*(Real.exp (-s)-Real.exp (-(c (some i)))))
 (old:Bool×Q)(terminal:Aw)(h:ℝ→ℝ)(ref:ℝ),
 let ε:=c30rTod5OriginalRatioScale false (c (some i))
 let ρ:=Real.exp (-(c (some i)))
 ε<εMax→ContDiffOn ℝ ∞ h (Ioo (-2*r₀) (2*r₀))→
 EqOn h (fun s:ℝ=>if κ=0 then ref+((ε/4+s)^(-(1/2:ℝ))-r₀^(-(1/2:ℝ))) else ref+(r₀^(1/2:ℝ)-(ε/4+s)^(1/2:ℝ))) (Ioo (3*ε/16) (2*r₀))→
 ∀(x:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q))),
 x.val.2∈R.side (some i)→-Real.log r₀≤((B.log (some i)) x.val.2.val).1→
 R.lo (some i)≤D.radius x.val.2.val→∀j,x∈((A.closedWrittenDoubleCover.repackNative L).chart j).source→
 OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt W old terminal (B.log (some i)) h ρ x j :=by
 classical
 letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
 letI(k:I):ChartedSpace Ω (Y k):=B.ch (some k)
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 intro X switch retained
 obtain ⟨r,h,hyp⟩:=the_actual_old_rounded_barrier_on_its_one_chosen_inner_cap_pays_both_real_solver_curvatures_all_the_way_across_the_closed_switch_and_unchanged_neck_to_its_fixed_reference_sphere N Qe B i κ (X i) switch retained
 refine ⟨r,h,?_⟩
 intro r₀ hr
 obtain ⟨δ,dpos,work⟩:=hyp r₀ hr
 refine ⟨δ,dpos,?_⟩
 intro c p φ D L A dom rd R tag P W installed scale kind grav clock radial lo hi G field cap side realGap old terminal h ref
 have Γγω:=the_one_actually_installed_end_cap_reads_the_four_chosen_intrinsic_screen_and_drift_fields_on_its_entire_true_receiving_angle_source (H:=H) B c p (D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) L A R P dom rd G X field cap i
 exact work c p D L A dom rd W.native R tag P W installed scale kind grav clock radial lo hi Γγω side realGap old terminal h ref
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_single_original_installation_of_this_chosen_physical_cap_gives_the_same_actual_old_solver_graph_all_five_tests_on_every_noncap_point_up_to_its_fixed_rim_without_assuming_an_extra_core_read_or_an_angular_slot_equation
