import C30RSeatEndsEachOfTheTwoActualMixedOriginalRindlerEndsAndAnyOfItsAlreadySelectedPhysicalCapScreensPayBothTrueInstalledPowerBarriersAndTheFullFirstJetOfTheVerySameSwitchR2
import C30RSeatEndsTheSameActualOrdinaryGaussianSharpRimHasOneClosedPhysicalAngularCoverOneLateTruncationAndUniformConstantsForBothInstalledPowerBarriersAndTheWholeMetricJetR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false
theorem the_same_selected_mixed_end_has_a_single_uniformly_late_physical_switch_cover_and_common_power_curvature_and_first_jet_constants_over_the_entire_original_angle
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 {old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option (edgeComponents R.sectionSet))}
 (W:C30RTod5OneActualNormalizedInnerRimClock adm («Y»:=↥c.val) old (some c))
 (l:ℝ)(late:W.cut≤l){Z:Type*}[TopologicalSpace Z](mark:↥c.val≃ₜ Z)
 (D:PhysicalReferenceForOneOriginalMark R c)(pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2))
 (G:Ω×Z→M)(κ T η:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)(period:∀y,D.P.eval T y=y)
 (move:∀p∈truePositiveNormalSquare η,∀s:ℝ,clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η→∀y:↥c.val,
   H.flow.eval s (G (p,mark y))=G (clockedOriginalNormalMove κ s p,mark (D.P.eval s y)))
 (event:∀s>l,∀y:↥c.val,(N.product (0,W.chart.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (A:∀z:Z,OriginalCountedPhysicalRindlerPatch H G κ z):
 letI:ChartedSpace Ω ↥c.val:=W.charted
 letI:IsManifold PC ∞ ↥c.val:=W.manifold
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let C:=fun i:edgeComponents R.sectionSet=>↥i.val
 let I:=Option (edgeComponents R.sectionSet)
 let Ang:=C30RTod5SharpRimAngle C
 let B:=fun j:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A j)
 let Fp:=fun (z:ℝ×Z)=>mark (D.P.eval z.1 (mark.symm z.2))
 ∃tr:↥c.val→ℝ×ℝ×ℝ,ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
 (∀y,Tendsto (fun r:ℝ=>let m:=G ((r,r),mark y);(N.electric m,N.magnetic m,N.twist m)) (𝓝[>] 0) (𝓝 (tr y))) ∧
 ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,
 (∀k:Z,∀y:↥c.val,mark y∈(A k).near→let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A k).θ
    X.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A k).g (θ y)).bilinearComp (mfderiv PC PC θ y) (mfderiv PC PC θ y))→
 ∀[fi:Fintype I],∀(atlas:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) C),
 atlas.log (some c)=W.chart→atlas.ch (some c)=W.charted→
 ∀(b p:ℝ),0<b→0<p→p<1→∀Z₀:Set E,IsCompact Z₀→(∀z∈Z₀,z 1∈Icc (1/2:ℝ) 1 ∧ (z 2,z 3)=(0:Ω))→
 let a:=fun k:↥c.val=>mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let other:=fun k:↥c.val=>(atlas.angle (some c) k).source
 let γ:=fun (y:↥c.val)(v w:Ω)=>X.γ y v w
 let Power:=fun (k:↥c.val)(U:Set Ω)=>
   let j:Σ i:I,Ang i:=⟨some c,k⟩
   letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=W.charted
   ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches N Qe atlas.log atlas.angle j mark G κ η l D.P Fp B (tr∘mark.symm) (mark k) U b p Z₀ γ
 let Jet:=fun (k:↥c.val)(U:Set Ω)=>
   let j:Σ i:I,Ang i:=⟨some c,k⟩
   letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=W.charted
   ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches N Qe atlas.log atlas.angle j mark G κ η l D.P Fp B (tr∘mark.symm) (mark k) U Z₀ γ
 ∃room:↥c.val→Set Ω,(∀k,IsOpen (room k) ∧ a k k∈room k) ∧
 ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle a other room
  (fun k U d m=>∃hp:Power k U,originalInstalledPhysicalPowerAt hp d m)
  (fun k U d M=>∃hj:Jet k U,originalInstalledPhysicalFirstJetAt hj d M):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=W.charted
 letI:IsManifold PC ∞ ↥c.val:=W.manifold
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 letI:CompactSpace ↥c.val:=by
   obtain ⟨x,hx⟩:=c.property
   exact isCompact_iff_compactSpace.mp (show IsCompact c.val from hx ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x).2.1)
 intro C I Ang B Fp
 obtain ⟨tr,sm,ti,lim,contract⟩:=the_actual_wholly_or_partly_attained_positive_rim_and_its_own_already_registered_physical_angle_pay_both_power_curvatures_and_the_full_four_derivative_error_of_their_true_signed_nonlinear_switch adm N Qe qa qb qψ R c W l late mark D pc G κ T η kp tp ep period move event A
 refine ⟨tr,sm,ti,lim,?_⟩
 intro X screen fi atlas same cch b p bp pp pl Z₀ zc zw a other γ Power Jet
 choose room opened cen paid using fun k:↥c.val=>contract X screen (mark k)
 have live(k:↥c.val):k∈(a k).source:=by
   have z:=(the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen N W.chart W.low l (W.deep.le.trans late) W.target W.smooth mark (A (mark k)) event).1
   change k∈(mark.toOpenPartialHomeomorph.trans (originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A (mark k))).θ).source
   rw [z];exact (A (mark k)).center
 have self(k:↥c.val):a k k∈room k:=cen k
 refine ⟨room,fun k=>⟨opened k,self k⟩,?_⟩
 unfold ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle
 refine the_same_compact_angular_body_has_one_finite_real_receiving_cover_one_late_cut_and_joint_bounds_for_the_actual_power_pressure_and_full_first_jet
    a live other (fun k=>(atlas.angle (some c) k).open_source) (atlas.angleCover (some c)) room opened self
    (fun k K d m=>∃hp:Power k K,originalInstalledPhysicalPowerAt hp d m)
    (fun k K d M=>∃hj:Jet k K,originalInstalledPhysicalFirstJetAt hj d M) ?_
 intro k U uc ur
 have h:=paid k U uc ur atlas k same cch b p bp pp pl Z₀ zc zw
 have hP:Power k U:=h.1
 have hJ:Jet k U:=h.2
 have pos:=hP;have jet:=hJ
 obtain ⟨dp,hp,m,hm,can⟩:=pos
 obtain ⟨dj,hj,M,Mp,first⟩:=jet
 exact ⟨⟨dp,hp,m,hm,hP,can⟩,⟨dj,hj,M,Mp,hJ,first⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_selected_mixed_end_has_a_single_uniformly_late_physical_switch_cover_and_common_power_curvature_and_first_jet_constants_over_the_entire_original_angle
