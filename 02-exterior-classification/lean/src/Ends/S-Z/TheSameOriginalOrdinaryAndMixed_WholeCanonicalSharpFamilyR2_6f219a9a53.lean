import C30RSeatEndsTheExactSignedCanonicalSharpTensorOnEveryOriginalPositiveGravityRoomPaysTheTrueNegativeInverseLogTimeAtItsVerySameRealOrMissingVertexR2
import C30RSeatEndsTheSameSignedNondegenerateRindlerRoomKeepsItsNegativeScaledPhysicalTimeCovectorOnOneActualOpenNeighborhoodForEverySharpParameterAtOnceR3
import C30RSeatEndsTheLocalAbsoluteInversePricesAtEachOriginalAngularMarkGiveOneRealFiniteRindlerTubeAndOneCommonDepthAndMarginForTheWholeCanonicalParameterIntervalR2
import C30RSeatEndsTheActualLogRatioClockInEachGenuineNondegenerateRindlerWriterReadsItsExactScaledCovectorEvenOnTheUnequalOrdinaryClockZeroAxesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic ClassificationInput
open scoped BigOperators Matrix ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][CompactSpace C]

/-- A statement on the true positively written old spacetime. The fixed two positive
axis ratios may differ on the actual ordinary zero-time section. -/
def OriginalSharpNondegeneratePhysicalClockTube
 (θ:∀i:C,OpenPartialHomeomorph C Ω)(X:C→E→M)(O:C→Set E)
 (Q:ℝ→(p:M)→TVec p→L[ℝ]TVec p→L[ℝ]ℝ)(κ μ ν:ℝ):Prop:=
 ∃(N:Finset C)(V:C→Set C)(d m:ℝ),0<d∧0<m∧(∀i,IsOpen (V i)∧i∈V i∧V i⊆(θ i).source)∧
 (∀y,∃i∈N,y∈V i)∧∀i∈N,∀y∈V i,∀r∈Ioo (0:ℝ) d,
 let z:=c30rTod5LiftArmScreen (θ i y)+r • (μ • eAxis 0+ν • eAxis 1)
 z∈O i ∧ ∀s∈Icc (0:ℝ) 1,
 let G:=restMassActualNativeSpacetimeTensorPull (X i) (Q s) z
 G.det<0 ∧ ∀(t:E→ℝ)(σ c:ℝ),σ^2=1→
 (t=ᶠ[𝓝 z] fun w=>c+(σ/(2*κ))*(Real.log (w 0)-Real.log (w 1)))→
 c30rTod5ActualClockDualSquare G (chartPartial t z) ≤ -m/r^2

private theorem original_fixed_positive_normal_ratio_and_its_genuine_signed_room_pay_one_small_true_tube
 (θ:∀i:C,OpenPartialHomeomorph C Ω)(self:∀i,i∈(θ i).source)(X:C→E→M)
 (Q:ℝ→(p:M)→TVec p→L[ℝ]TVec p→L[ℝ]ℝ)(g:C→ℝ→Cov2)(O:C→Set E)(op:∀i,IsOpen (O i))
 (box:∀i,c30rTod5LiftArmScreen (θ i i)∈O i)
 (smooth:∀i,∀s∈Icc (0:ℝ) 1,∀k j:Ix4,ContinuousAt (fun z:ℝ×E=>g i z.1 z.2 k j) (s,c30rTod5LiftArmScreen (θ i i)))
 (physical:∀i,∀s∈Icc (0:ℝ) 1,∀z∈O i,0<z 0→0<z 1→g i s z=restMassActualNativeSpacetimeTensorPull (X i) (Q s) z)
 (κ μ ν:ℝ)(kp:0<κ)(mp:0<μ)(np:0<ν)
 (corn:∀i,∀s∈Icc (0:ℝ) 1,let x:=c30rTod5LiftArmScreen (θ i i)
    (g i s x).det<0 ∧ c30rTod5ActualClockDualSquare (g i s x) (originalCanonicalSharpLogCovector (2*κ*μ)⁻¹ (2*κ*ν)⁻¹)<0):
 OriginalSharpNondegeneratePhysicalClockTube θ X O Q κ μ ν:=by
 classical
 let α:=originalCanonicalSharpLogCovector (2*κ*μ)⁻¹ (2*κ*ν)⁻¹
 let dir:E:=μ • eAxis 0+ν • eAxis 1
 have each(i:C):∃c>0,∃V:Set E,IsOpen V∧c30rTod5LiftArmScreen (θ i i)∈V∧∀s∈Icc (0:ℝ) 1,∀z∈V,
    (g i s z).det<0∧c30rTod5ActualClockDualSquare (g i s z) α≤ -c:=
   the_true_jointly_smooth_signed_non_degenerate_sharp_metric_and_its_actual_log_time_covector_have_a_single_negative_dual_margin_on_one_real_neighborhood_of_the_same_corner (g i) _ α (smooth i) (corn i)
 obtain ⟨N,V,d,m,dp,mp',sub,cover,all⟩:=all_actual_compactly_labelled_positive_normal_clock_rooms_have_one_finite_source_cover_and_one_absolute_inverse_time_margin_on_every_small_radius_and_every_sharp_parameter θ self g O op (fun i=>c30rTod5LiftArmScreen (θ i i)) (fun _=>rfl) box dir α each
 refine ⟨N,V,d,m,dp,mp',sub,cover,?_⟩
 intro i hi y hy r hr z
 have VZ:=all i hi y hy r ⟨hr.1.le,hr.2⟩
 have za:z 0=μ*r:=by simp [z,c30rTod5LiftArmScreen,eAxis,mul_comm]
 have zb:z 1=ν*r:=by simp [z,c30rTod5LiftArmScreen,eAxis,mul_comm]
 refine ⟨VZ.1,?_⟩
 intro s hs G
 have real:g i s z=G:=physical i s hs z VZ.1 (za ▸ mul_pos mp hr.1) (zb ▸ mul_pos np hr.1)
 have h:=VZ.2 s hs
 change (g i s z).det<0∧c30rTod5ActualClockDualSquare (g i s z) α≤ -m at h
 rw [real] at h
 refine ⟨h.1,?_⟩
 intro t σ c sign read
 have eq: r^2*c30rTod5ActualClockDualSquare G (chartPartial t z)=c30rTod5ActualClockDualSquare G α:=
  (the_logarithmic_reading_of_one_genuine_physical_clock_on_its_positive_double_axis_room_pays_its_exact_scaled_covector_and_dual_square_at_any_fixed_positive_normal_ratio t z κ σ c r μ ν kp hr.1 mp np sign za zb read).2 G
 apply (le_div_iff₀ (sq_pos_of_pos hr.1)).2
 rw [mul_comm,eq];exact h.2

theorem each_actual_mixed_positive_rim_pays_the_uniform_negative_canonical_inverse_of_its_original_log_clock_on_its_whole_small_physical_angular_tube
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y:Ω×C→M}{κ:ℝ}(kp:0<κ)(A:∀i:C,OriginalCountedPhysicalRindlerPatch H Y κ i)
 (B:∀i,OriginalCountedSignedSharpRindlerRoom Qe adm (A i))(μ ν:ℝ)(mp:0<μ)(np:0<ν):
 OriginalSharpNondegeneratePhysicalClockTube (fun i=>(A i).θ) (fun i=>(A i).X) (fun i=>((B i).O:Set E)) (c30rGlobalSharpTensor Qe) κ μ ν:=by
 let x(i:C):=c30rTod5LiftArmScreen ((A i).θ i)
 have inc(i:C):x i∈(B i).O:=by
   have k: x i∈(B i).K:=(B i).cast_foot i (B i).center
   simpa only [zero_smul,add_zero] using ((B i).inside (x i) k 0 (show (0:ℝ)∈Icc 0 (B i).d from ⟨le_rfl,(B i).pos.le⟩))
 apply original_fixed_positive_normal_ratio_and_its_genuine_signed_room_pay_one_small_true_tube (fun i=>(A i).θ) (fun i=>(A i).use (A i).center) (fun i=>(A i).X) (c30rGlobalSharpTensor Qe) (fun i=>(B i).g) (fun i=>((B i).O:Set E)) (fun i=>(B i).O.isOpen) inc (κ:=κ) (μ:=μ) (ν:=ν)
 · exact fun i s hs k j=>((B i).signed s hs _ (inc i) k j).continuousAt
 · exact fun i=>(B i).physical
 · exact kp
 · exact mp
 · exact np
 · intro i
   exact the_same_signed_sharp_tensor_of_each_true_mixed_rindler_room_has_its_genuine_negative_model_dual_clock_on_its_unreplaced_physical_angular_screen Qe adm (A i) (B i) _ _ (by positivity) (by positivity)

theorem each_original_positive_gravity_gaussian_arm_pays_the_uniform_negative_sharp_clock_inverse_on_its_true_unequal_axis_ratio_tube
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}(kp:0<κ)(A:∀i:C,ActualNativeGaussianFermiWriter H J κ T i)
 (B:∀i,OriginalCountedSignedSharpOrdinaryRoom Qe adm (A i))(μ ν:ℝ)(mp:0<μ)(np:0<ν):
 OriginalSharpNondegeneratePhysicalClockTube (chartAt Ω) (actualArmSpacetimeRead J κ) (fun i=>((B i).O:Set E)) (c30rGlobalSharpTensor Qe) κ μ ν:=by
 let x(i:C):=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 have inc(i:C):x i∈(B i).O:=by
   have k:x i∈(B i).K:=(B i).cast_foot i (B i).center
   simpa only [zero_smul,add_zero] using ((B i).inside (x i) k 0 (show (0:ℝ)∈Icc 0 (B i).d from ⟨le_rfl,(B i).pos.le⟩))
 apply original_fixed_positive_normal_ratio_and_its_genuine_signed_room_pay_one_small_true_tube (chartAt Ω) (fun i=>mem_chart_source Ω i) (actualArmSpacetimeRead J κ) (c30rGlobalSharpTensor Qe) (fun i=>(B i).g) (fun i=>((B i).O:Set E)) (fun i=>(B i).O.isOpen) inc (κ:=κ) (μ:=μ) (ν:=ν)
 · exact fun i s hs k j=>((B i).signed s hs _ (inc i) k j).continuousAt
 · exact fun i=>(B i).physical
 · exact kp
 · exact mp
 · exact np
 · intro i
   exact the_same_signed_sharp_tensor_of_each_true_ordinary_material_arm_has_its_genuine_negative_model_dual_clock_on_the_real_unreplaced_gaussian_angular_screen Qe adm (A i) (B i) _ _ (by positivity) (by positivity)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_mixed_positive_rim_pays_the_uniform_negative_canonical_inverse_of_its_original_log_clock_on_its_whole_small_physical_angular_tube
#print axioms EMClassification.C30RSeatEnds.each_original_positive_gravity_gaussian_arm_pays_the_uniform_negative_sharp_clock_inverse_on_its_true_unequal_axis_ratio_tube
