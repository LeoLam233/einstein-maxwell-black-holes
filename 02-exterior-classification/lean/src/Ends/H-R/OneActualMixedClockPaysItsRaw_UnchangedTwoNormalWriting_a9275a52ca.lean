import C30RSeatEndsTheUnmodifiedDeepPositiveWedgeOfEitherFullOrPartlyMissingHorizonPaysBothActualPowerGraphCurvaturesAndPressureAtItsOwnTrueRadiusBeforeTheLaterDoubleCutR3
import C30RSeatEndsTheActualMetricOfAnAlreadyInstalledMixedCapPaysBothAngularOverlapJacobiansItsOwnStationaryDerivativeAndTheWholeWrittenScreenOnTheVerySameMeasuredRindlerFootR2
import C30RSeatEndsEitherGenuineMixedClockOwnsTheSignedSharpMetricAndOneStationarySmoothTripleOfADMTracesOnAnyOfItsAlreadySelectedActualRindlerReceiversR2
import C30RSeatEndsTheTwoActualMixedTerminalSwitchEstimatesReferToExactlyTheSameInstalledTensorAndTimeRowWhenTheirMaterialReceiverAndOldAngleAreFixed
import C30RTod5EveryActualPositiveMixedReceivingRoomReadsItsOriginalStationaryAngularActionJointlyAtEveryRealTimeInItsRegisteredSmoothAngularBookR3
import C30RTod5TheActualInnerAndOuterRimPacketsDetermineOneCanonicalHeterogeneousAngularAtlasOnTheirOwnLabelsR2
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
theorem the_same_actual_double_normal_mixed_receiving_family_with_its_own_Cauchy_material_angle_has_both_untouched_and_installed_power_graph_pressures_and_curvatures_before_selecting_a_physical_point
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
 ∀k:Z,∃room:Set Ω,IsOpen room ∧ (B k).θ k∈room ∧
 ∀K:Set Ω,IsCompact K→K⊆room→∀[fi:Fintype I],
 ∀(atlas:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) C)(j₀:↥c.val),
 atlas.log (some c)=W.chart → atlas.ch (some c)=W.charted →
 ∀(b p:ℝ),0<b→0<p→p<1→∀Z₀:Set E,IsCompact Z₀→(∀z∈Z₀,z 1∈Icc (1/2:ℝ) 1 ∧ (z 2,z 3)=(0:Ω))→
 let j:Σ i:I,Ang i:=⟨some c,j₀⟩
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=W.charted
 letI:IsManifold PC ∞ (C30RTod5SharpRimAngle C j.1):=W.manifold
 let γ:=fun (y:↥c.val)(u v:Ω)=>X.γ y u v
 (let ψ:=actualTwoRatioRindlerShape 1 1 κ
 let written:=fun (s ε:ℝ)(x:Ω)=>actualRindlerShrunkFourTensor (B k).X Qe s ε (c30rTod5LiftArmScreen x) ψ
 let slope:=fun (a:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5ActualNondegenerateScaledPowerSlope b p a (w 1) else 0
 ∃η₀>0,∃cmin>0,∀s∈Icc (0:ℝ) 1,∀x∈K,∀ε∈Ioo (0:ℝ) η₀,∀z∈Z₀,
 let metric:=written s ε x;let a:=ε^p
 (metric z).det<0 ∧ 0<stationaryGraphPressure metric (slope a) z ∧ 0<stationaryGraphPressure metric (slope (-a)) z ∧
 chartVectorDivergence metric (stationaryGraphNormalCoord metric (slope a)) z≤ -cmin*a ∧
 cmin*a≤chartVectorDivergence metric (stationaryGraphNormalCoord metric (slope (-a))) z) ∧
 ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches N Qe atlas.log atlas.angle j mark G κ η l D.P Fp B (tr∘mark.symm) k K b p Z₀ γ ∧
 ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches N Qe atlas.log atlas.angle j mark G κ η l D.P Fp B (tr∘mark.symm) k K Z₀ γ:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=W.charted
 letI:IsManifold PC ∞ ↥c.val:=W.manifold
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 intro C I Ang B Fp
 obtain ⟨SB,U,tr,sm,ti,lim,trace,fc,id₀,act⟩:=the_genuine_mixed_R20_clock_can_use_any_fixed_physical_receiving_family_for_its_signed_Ernst_metrics_and_its_single_intrinsic_stationary_triple_of_actual_ADM_limits adm N Qe qa qb qψ W l late mark D.P pc G κ T η kp tp ep period move event B
 have flight(r:ℝ)(hr:r∈Ioo (0:ℝ) η)(t:ℝ)(y:↥c.val)(hh:(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η):
    H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (D.P.eval t y)):=by
   have ex:clockedOriginalNormalMove κ t (r,r)=(r*Real.exp (κ*t),r*Real.exp (-(κ*t))):=by simp only [clockedOriginalNormalMove,mul_comm]
   exact (move (r,r) ⟨hr,hr⟩ t (ex.symm ▸ hh) y).trans (congrArg (fun u:Ω=>G (u,mark (D.P.eval t y))) ex)
 have flow:=c30rTod5_the_same_mixed_end_angular_stationary_motion_is_jointly_smooth_at_every_real_time_in_its_literal_registered_angular_model N W.chart W.low l (W.deep.le.trans late) W.target W.smooth mark G κ η ep A event (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2) pc (fun r h q=>flight r h q.1 q.2)
 refine ⟨tr,sm,ti,lim,?_⟩
 intro X account k
 have iso:=c30rTod5_the_same_native_mixed_cap_gamma_is_preserved_by_its_very_own_actual_stationary_generator_all_times adm N W l late mark G κ η kp ep A event D.P flight X (fun j=>account (mark j)) flow
 have geometry:=the_genuine_receiving_foot_of_each_original_mixed_clock_owns_all_angular_transition_derivatives_its_stationary_velocity_and_the_same_physical_screen_of_any_fixed_installed_cap N W.chart W.low l (W.deep.le.trans late) W.target W.smooth mark A event D.P flow X account k
 let a:=mark.toOpenPartialHomeomorph.trans (B k).θ
 let room:=a.target∩(fun m:Ω=>mark (a.symm m)) ⁻¹' (SB k).near
 have op:IsOpen room:=(mark.continuous.comp_continuousOn a.continuousOn_symm).isOpen_inter_preimage a.open_target (SB k).open_near
 have src:a.source=mark ⁻¹' (A k).near:=geometry.1
 have inn:mark.symm k∈a.source:=by rw [src];change mark (mark.symm k)∈(A k).near;rw [mark.apply_symm_apply];exact (A k).center
 have cen:a (mark.symm k)∈room:=by
   refine ⟨a.map_source inn,?_⟩;change mark (a.symm (a (mark.symm k)))∈(SB k).near
   rw [a.left_inv inn,mark.apply_symm_apply];exact (SB k).center
 have ck:a (mark.symm k)=(B k).θ k:=by change (B k).θ (mark (mark.symm k))=_;rw [mark.apply_symm_apply]
 refine ⟨room,op,ck ▸ cen,?_⟩
 intro K kc kr fi atlas j₀ same cch b p bp pp pl Z₀ zc zw j
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=W.charted
 letI:IsManifold PC ∞ (C30RTod5SharpRimAngle C j.1):=W.manifold
 intro γ
 have realEvent(s:ℝ)(hs:l<s)(y:↥c.val):
    (N.product (0,(atlas.log j.1).symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y):=by
   change (N.product (0,(atlas.log (some c)).symm (s,y))).val=_;rw [same];exact event s hs y
 have readN(m:Ω)(hm:m∈room):m∈(B k).θ.target ∧ (B k).θ.symm m∈(B k).near ∧ (B k).θ.symm m∈(SB k).near:=by
   have ha:a.symm m∈a.source:=a.map_target hm.1
   rw [src] at ha
   have eq:mark (a.symm m)=(B k).θ.symm m:=mark.apply_symm_apply _
   change mark (a.symm m)∈(A k).near at ha
   have hb:mark (a.symm m)∈(SB k).near:=hm.2
   rw [eq] at ha hb
   exact ⟨hm.1.1,ha,hb⟩
 have ge:=geometry.2.2.2
 have sameP(t:ℝ)(y:↥c.val):mark (D.P.eval t y)=Fp (t,mark y):=by simp only [Fp,mark.symm_apply_apply]
 have inv(t:ℝ)(z:Z):(tr∘mark.symm) (Fp (t,z))=(tr∘mark.symm) z:=by simpa only [Fp,Function.comp_apply,mark.symm_apply_apply] using ti t (mark.symm z)
 have ys:ContMDiffOn PC PC ∞ (atlas.angle j.1 j.2) (atlas.angle j.1 j.2).source:=by
   have out:=atlas.angleSmooth (some c) j₀
   rw [cch] at out;exact out
 have yr:ContMDiffOn PC PC ∞ (atlas.angle j.1 j.2).symm (atlas.angle j.1 j.2).target:=by
   have out:=atlas.angleInvSmooth (some c) j₀;rw [cch] at out;exact out
 constructor
 · exact the_same_untouched_physical_two_normal_wedge_pays_the_upper_and_lower_genuine_mean_curvatures_on_its_own_every_small_scale_before_any_choice_of_a_later_cut H N Qe qa qb qψ G κ η ep Fp fc id₀ act B SB U (tr∘mark.symm) trace k Z₀ zc (fun z hz=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (zw z hz).1.1) 1 1 zero_lt_one zero_lt_one room K op kc kr readN (fun m h=>(ge m h.1).2.1) (fun m h=>(ge m h.1).2.2.1) kp b p bp pp pl (fun z hz=>⟨⟨(zw z hz).1.1,le_trans (zw z hz).1.2 (by norm_num)⟩,(zw z hz).2⟩) (fun m h=>(ge m h.1).2.2.2)
 · exact the_two_sided_power_barrier_and_the_full_first_jet_of_a_single_installed_actual_mixed_end_are_simultaneously_controlled_in_the_same_physical_clock_and_receiving_frame N Qe qa qb qψ atlas.log atlas.angle j mark G κ η l ep D.P flow Fp fc id₀ act sameP realEvent B SB U (tr∘mark.symm) trace k room K op kc kr readN (fun m h=>(ge m h.1).2.1) (fun m h=>(ge m h.1).2.2.1) (fun m h=>(ge m h.1).2.2.2) kp b p bp pp pl Z₀ zc zw γ iso inv geometry.2.1 geometry.2.2.1 ys yr (fun m h=>(ge m h.1).1)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_double_normal_mixed_receiving_family_with_its_own_Cauchy_material_angle_has_both_untouched_and_installed_power_graph_pressures_and_curvatures_before_selecting_a_physical_point
