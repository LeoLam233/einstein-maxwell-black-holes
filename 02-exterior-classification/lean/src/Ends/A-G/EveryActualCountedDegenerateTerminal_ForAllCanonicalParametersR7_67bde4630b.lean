import C30RSeatEndsEveryDeepPointOfTheOriginalPositiveGravityCountedTimeZeroMapAndItsEntireActualOrbitCarryTheUniformInverseClockPriceOfTheSameCanonicalFamily
import C30RSeatEndsTheActualUniformCanonicalSharpMetricAndTrueClockOnEveryCompactUnitRadiusLaunchOfTheSameDeformedExtremeEndGiveItsPhysicalInverseSquareAtAllParametersR6
import C30RSeatEndsEveryNonsingularPhysicalTerminalPullbackReadsTheTrueClockAndTheSameCanonicalErnstMetricOnAllRealStationaryTranslatesR2
import C30RSeatEndsEachActualClockZeroEventOfTheDegenerateCountedEndIsTheLiteralUnitRatioPointOfItsOriginalScaledGaussianWriterAtEveryPositiveDepth
open Set Function Filter Topology Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 Tod3.StationaryRicci WedgeEdge
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C][CompactSpace C][Nonempty C][T2Space C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]

theorem the_same_density_normalized_extreme_terminal_keeps_one_uniform_negative_inverse_square_for_its_genuine_physical_clock_on_every_deep_orbit_even_after_the_entire_canonical_Ernst_deformation
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 {I:Type*}(book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I)(idx:I)
 (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book idx)(write:ℝ→C→M)
 (zero:∀s>W.cut,∀y,∃h:write s y∈H.outside,W.chart.symm (s,y)=H.actualOrbitProjection ⟨write s y,h⟩ ∧ W.time.t (write s y)=0)
 {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)(ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P (orientedStationaryTime up z.1) z.2))(p0:∀y,P (orientedStationaryTime up 0) y=y)
 (horizon:C→(ℝ×(ℝ×ℝ)))(hm:ContMDiff PC 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ horizon)
 (Φ:C×ℝ→C)(inv:∀s y,Γ (Φ (y,s))=Γ y)
 (cut:∀s y,write s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
 (w:ℝ)(wp:0<w)(clock:∀r∈Ioo (0:ℝ) w,∀v y,W.time.t (j r (v,y))=orientedStationaryTime up (v+Γ y/r))
 (sharp:∀(i:C)(K:Set (ℝ×Ω)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d→
  let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
  let X:=originalChargedScaledCorotatingEvent j i Γ Φ
  ∃δ>0,∀a b:Ix4,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
    |gncActualOrdinaryWord I (fun q=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) q a b) z-
    gncActualOrdinaryWord I (fun q=>originalSharpExtremePhysicalLimit A Γ horizon P up i s q a b) z|≤L*ε):
 OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe W.time.t write:=by
 classical
 obtain ⟨b,_,maxi⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty gs.continuous.continuousOn
 let e : (i:C) → OpenPartialHomeomorph C Ω := chartAt Ω
 let K:=fun i:C=>Metric.closedBall (e i i) ((A i).d/2)
 let V:=fun i:C=>(e i).source∩(e i) ⁻¹' Metric.ball (e i i) ((A i).d/2)
 have dp(i:C):0<(A i).d:=(A i).positive.2
 have vo(i:C):IsOpen (V i):=(e i).continuousOn.isOpen_inter_preimage (e i).open_source Metric.isOpen_ball
 have vi(i:C):i∈V i:=⟨mem_chart_source Ω i,Metric.mem_ball_self (half_pos (dp i))⟩
 have localP(i:C):∃δ>0,∃m>0,∀r∈Ioo (0:ℝ) δ,∀y∈V i,∀s∈Icc (0:ℝ) 1,
    let X:=originalChargedScaledCorotatingEvent j i Γ Φ r
    let z:=originalChargedNativePhaseVector (0,1,e i y)
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z
    G.det<0 ∧ c30rTod5ActualClockDualSquare G (chartPartial (W.time.t∘X) z)≤ -m/r^2:=by
   have ks:K i⊆Metric.ball (e i i) (A i).d:=Metric.closedBall_subset_ball (half_lt_self (dp i))
   obtain ⟨δ,dpos,m,mp,pass⟩:=the_all_order_sharp_estimate_on_this_same_physical_extreme_writer_pays_the_registered_inverse_clock_on_its_true_compact_unit_radius_slice Qe A owns Γ gs gp pde P up ps p0 horizon hm Φ inv W.time.t w wp clock (Γ b) (gp b) (fun z=>maxi (mem_univ z)) i (K i) (isCompact_closedBall _ _) ks (sharp i)
   refine ⟨δ,dpos,m,mp,?_⟩
   intro r hr y hy s hs
   exact pass r hr (e i y) (Metric.ball_subset_closedBall hy.2) s hs
 choose δ pp m mp line using localP
 obtain ⟨N,cov⟩:=isCompact_univ.elim_finite_subcover V vo (fun x _=>mem_iUnion.mpr ⟨x,vi x⟩)
 have low(F:Finset C):∃l>0,∀i∈F,l≤min (δ i) (m i):=by
   induction F using Finset.induction_on with
   | empty=>exact ⟨1,by norm_num,by simp⟩
   | @insert i F ni ih=>
     obtain ⟨a,ap,small⟩:=ih
     refine ⟨min (min (δ i) (m i)) a,lt_min (lt_min (pp i) (mp i)) ap,?_⟩
     intro k hk;rcases Finset.mem_insert.mp hk with rfl|hk
     · exact min_le_left _ _
     · exact (min_le_right _ _).trans (small k hk)
 obtain ⟨l,lp,small⟩:=low N
 obtain ⟨uo,satt⟩:=the_actual_time_zero_material_reading_puts_its_same_non_degenerate_angular_rim_and_each_of_its_points_in_the_open_saturation_of_the_original_deep_end_clock adm book idx W write zero
 refine ⟨min l (Real.exp (-W.cut)),l,lt_min lp (Real.exp_pos _),lp,?_⟩
 intro r hr y
 obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp (cov (mem_univ y))
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ r
 let z:=originalChargedNativePhaseVector (0,1,e i y)
 have id:X z=write (-Real.log r) y:=(the_registered_clock_zero_event_of_this_same_extreme_end_is_the_actual_physical_scaled_writer_at_its_unit_radial_ratio j Γ Φ inv write cut i y hy.1 r hr.1).1
 have hr₁:r∈Ioo (0:ℝ) (δ i):=⟨hr.1,hr.2.trans_le ((min_le_left _ _).trans ((small i hi).trans (min_le_left _ _)))⟩
 have act:=satt r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ y
 have det: (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 1) z).det≠0:=(line i r hr₁ y hy 1 (by constructor <;>norm_num)).1.ne
 have md:MDifferentiableAt STModel STModel X z:=the_nonzero_determinant_of_the_genuine_written_physical_metric_certifies_differentiability_of_that_same_receiving_map z _ det
 have sat:X z∈c30rTod5ActualPhysicalSaturation adm {q|q∈W.chart.source ∧ W.cut<(W.chart q).1}:=by rw [id]; exact act.1
 refine ⟨X,z,id,?_⟩
 intro t
 let transport:=fun (s:ℝ)=>a_genuine_once_differentiable_scaled_terminal_reading_preserves_the_physical_clock_and_canonical_two_tensor_on_each_actual_stationary_translate adm Qe uo W.time X z md sat t s
 refine ⟨?_,?_⟩
 · have time:W.time.t (H.flow.eval t (X z))=t+W.time.t (X z):=(transport 1).2.1
   rwa [id,act.2,add_zero] at time
 · intro s hs
   obtain ⟨equal,_,germ⟩:=transport s
   dsimp only
   rw [equal,germ]
   obtain ⟨negative,paid⟩:=line i r hr₁ y hy s hs
   exact ⟨negative,paid.trans (div_le_div_of_nonneg_right (neg_le_neg ((small i hi).trans (min_le_right _ _))) (sq_nonneg r))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_density_normalized_extreme_terminal_keeps_one_uniform_negative_inverse_square_for_its_genuine_physical_clock_on_every_deep_orbit_even_after_the_entire_canonical_Ernst_deformation
