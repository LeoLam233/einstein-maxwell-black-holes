import C30RSeatEndsTheRetainedUnmodifiedChargedExtremeCollarOfTheOriginalCanonicalExteriorPaysBothStrictPowerGraphCurvaturesAtItsOwnTrueRadiusBeforeAnyOtherDoubleCutIsChosenR2
import C30RSeatEndsEveryRealCanonicalClosedSwitchOfTheSameGenuineCofinalDegenerateHorizonHasOneUniformRadiusForTheTrueGraphPressuresAndBothPhysicalPowerBarrierMeanCurvatureSignsR2
import C30RSeatEndsTheSameCompactPhysicalPowerAndJetCoverAutomaticallyStaysInsideItsActualSignedGaussianWritersAtEveryPointOfBothClosedSwitchEdges
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


open scoped Matrix.Norms.Elementwise
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
variable {GBase GTarget J₁ Lb:Type*}[TopologicalSpace GBase]{height:GBase→ℝ}{Ss:Set ℝ}
 {C₀:ActualPhysicalDoubleChartCover height GTarget SpaceModel}
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
def OriginalCanonicalUncutExtremePowerPriceAt
 (written:ℝ→ℝ→E→Mat)(K:Set (ℝ×Y))(p L η m:ℝ):Prop:=
 let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let slope:=fun (a:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5DegenerateScaledPowerSlope L p a (w 1) else 0
 ∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
 let g:=written ε s;let a:=ε^(1-p)
 (g z).det<0 ∧ 0<stationaryGraphPressure g (slope a) z ∧ 0<stationaryGraphPressure g (slope (-a)) z ∧
 chartVectorDivergence g (stationaryGraphNormalCoord g (slope a)) z≤ -m*a ∧
 m*a≤chartVectorDivergence g (stationaryGraphNormalCoord g (slope (-a))) z

theorem the_same_actual_extreme_Gaussian_pays_uniform_retained_power_graph_pressures_and_both_curvature_prices_on_one_finite_angular_domain_family_at_all_its_own_small_scales_and_unbounded_times
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)(Qe:ActualNormalizedErnstPotentials H)
 (aeq:adm.electric=Qe.a)(beq:adm.magnetic=Qe.b)(teq:adm.twist=Qe.ψ)
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 letI : IsManifold PC ∞ ↥c.val := model.2.1
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
 ∀(W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))→
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→(∀x,Φ (x,0)=x)→
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)→(∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))→
 (∀s y,Γ (Φ (y,s))=Γ y)→
 (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w)→
 (∃a>0,∀x,Φ (x,a)=x)→
 (∀s y,Γ (D.P.eval s y)=Γ y)→(∀s t y,D.P.eval s (Φ (y,t))=Φ (D.P.eval s y,t))→
 OriginalActualCorotatingChargedGaussianMetric A Γ Φ→

 ∀(J₀:ℝ→↥c.val→M)(horizon:↥c.val→V₃),
 (∀ᶠ s:ℝ in atTop,∀y,J₀ s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))→
 (∀y,Tendsto (fun s:ℝ=>let m:=J₀ s y;(adm.electric m,adm.magnetic m,adm.twist m)) atTop (𝓝 (horizon y)))→

 ∀p∈Ioo (0:ℝ) 1,∀L>0,
 let a:=fun k:↥c.val=>chartAt Y k
 let live:=fun k:↥c.val=>Metric.ball (a k k) (A k).d
 let K:=fun U:Set Y=>Icc (1/2:ℝ) 1 ×ˢU
 ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle a (fun _=>univ) live
  (fun k U d m=>OriginalCanonicalUncutExtremePowerPriceAt (fun ε s=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j k Γ Φ ε) (c30rGlobalSharpTensor Qe s)) (K U) p L d m)
  (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice time Qe R c k j Γ Φ D.P up A horizon (K U) d B):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 letI:Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cx ▸ geom.2.2.1)
 letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace
 intro p pp L Lp a live K
 unfold ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle
 refine the_same_compact_angular_body_has_one_finite_real_receiving_cover_one_late_cut_and_joint_bounds_for_the_actual_power_pressure_and_full_first_jet
   a (fun k=>mem_chart_source Y k) (fun _=>univ) (fun _=>isOpen_univ) (fun _=>mem_univ _) live
   (fun _=>Metric.isOpen_ball) (fun k=>Metric.mem_ball_self (A k).positive.2)
  (fun k U d m=>OriginalCanonicalUncutExtremePowerPriceAt (fun ε s=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j k Γ Φ ε) (c30rGlobalSharpTensor Qe s)) (K U) p L d m)
  (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice time Qe R c k j Γ Φ D.P up A horizon (K U) d B) ?_
 intro k U uc us
 have kc:IsCompact (K U):=isCompact_Icc.prod uc
 have band:K U⊆Icc (1/2:ℝ) 2 ×ˢlive k:=fun z hz=>⟨⟨hz.1.1,hz.1.2.trans (by norm_num)⟩,us hz.2⟩
 have pos:K U⊆Ioi (0:ℝ) ×ˢlive k:=fun z hz=>⟨lt_of_lt_of_le (by norm_num) hz.1.1,us hz.2⟩
 exact ⟨the_same_original_canonical_extreme_horizon_pays_both_real_power_graph_curvature_signs_and_true_pressure_on_its_unmodified_collar_at_every_small_intrinsic_radius_independently_of_any_later_cut adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace k (K U) kc band p pp L Lp,
   every_genuine_charged_degenerate_end_of_the_original_marked_exterior_pays_its_uniform_metric_and_full_first_derivative_remainder_on_every_actual_closed_switch_of_its_own_installed_cofinal_double_on_all_times_and_the_entire_canonical_parameter_interval adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace k (K U) kc pos⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_extreme_Gaussian_pays_uniform_retained_power_graph_pressures_and_both_curvature_prices_on_one_finite_angular_domain_family_at_all_its_own_small_scales_and_unbounded_times
