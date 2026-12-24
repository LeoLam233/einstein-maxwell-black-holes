import C30RSeatEndsTheTrueOriginalExtremeCorotatingWriterHasOneUniformPhysicalTimelikeLineWithItsExactMovingAngularLegOnEveryCompactRangeOfPositiveRatiosAtAllTimesAndAllErnstParametersR5
import C30RSeatEndsTheActuallyUnscaledDensityWriterReadsItsSameTimeMinusPhysicalRadiusTimesAngularDriftTangentWithoutSubstitutingAnAuxiliaryStationaryVectorR4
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
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]

theorem the_literal_unscaled_extreme_stationary_physical_time_minus_radius_times_its_original_angular_drift_has_the_actual_model_square_to_cubic_error_and_a_strict_quadratic_timelike_gap_at_all_times_over_the_whole_Ernst_interval
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)
 {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)(ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P (orientedStationaryTime up z.1) z.2))(p0:∀y,P (orientedStationaryTime up 0) y=y)
 (horizon:C→(ℝ×(ℝ×ℝ)))(hm:ContMDiff PC 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ horizon)
 (Φ:C×ℝ→C)
 (i:C)(K:Set Ω)(kc:IsCompact K)(sub:K⊆Metric.ball (chartAt Ω i i) (A i).d)
 (sharp:∀K':Set (ℝ×Ω),IsCompact K'→K'⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d→
  let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
  let X:=originalChargedScaledCorotatingEvent j i Γ Φ
  ∃δ>0,∀a b:Ix4,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K',
    |gncActualOrdinaryWord I (fun q=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) q a b) z-
    gncActualOrdinaryWord I (fun q=>originalSharpExtremePhysicalLimit A Γ horizon P up i s q a b) z|≤L*ε):
 ∃L≥0,∃m>0,∃δ>0,∀r∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀T:ℝ,∀y∈K,
 let e:=chartAt Ω i
 let F:=originalChargedScaledCorotatingEvent j i Γ Φ 1
 let q:=originalChargedNativePhaseVector (T,r,y)
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm) y
 let h:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
 let Y:=fderiv ℝ (fun a:ℝ×Ω=>e (P (orientedStationaryTime up a.1) (e.symm a.2))) (0,y) (1,0)
 let u:=horizon (e.symm y)
 let ℓ:=actualExtremeSharpCanonicalAngularWeight s (h Y Y) u.1 u.2.1 u.2.2
 let v:=originalSharpExtremeTimeMinusDriftTangent r w
 let B:=c30rGlobalSharpTensor Qe s
 let trueT:=mfderiv NativeSpaceTimeModel STModel F q v
 0<ℓ*Γ (e.symm y) ∧
 |B (F q) trueT trueT - (-(ℓ*Γ (e.symm y))*r^2)|≤L*r^3 ∧
 B (F q) trueT trueT≤ -m*r^2:=by
 let e:=chartAt Ω i
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm)
 let J:=originalChargedScaledCorotatingEvent j i Γ Φ
 let v:=fun (t x:ℝ)(y:Ω)=>originalChargedNativePhaseVector (t,x,y)
 let K':=({1}:Set ℝ)×ˢK
 have ks:K'⊆Ioi (0:ℝ)×ˢMetric.ball (e i) (A i).d:=by
   intro p hp
   have he:p.1=1:=hp.1
   refine ⟨?_,sub hp.2⟩;change 0<p.1;rw [he];norm_num
 obtain ⟨L,Lp,m,mp,δ,dp,pass⟩:=the_complete_Ernst_family_on_the_same_actual_degenerate_end_possesses_the_uniformly_timelike_genuine_time_minus_radial_ratio_times_angular_drift_line_and_its_full_metric_price_on_every_compact_positive_ratio_angular_launch Qe A owns Γ gs gp pde P up ps p0 horizon hm Φ i K' (isCompact_singleton.prod kc) ks sharp
 refine ⟨L,Lp,m,mp,δ,dp,?_⟩
 intro r hr s hs T y hy
 let B:=c30rGlobalSharpTensor Qe s
 let z:=v (r*T) 1 y
 let q:=v T r y
 let u:=originalSharpExtremeTimeMinusDriftTangent 1 (w y)
 let v₁:=originalSharpExtremeTimeMinusDriftTangent r (w y)
 let dy:=mfderiv NativeSpaceTimeModel STModel (J r) z u
 let vu:=mfderiv NativeSpaceTimeModel STModel (J 1) q v₁
 let E0:=frameTwoEval (originalSharpExtremePhysicalLimit A Γ horizon P up i s z) (originalSharpExtremeTimelikeLine 1 (w y)) (originalSharpExtremeTimelikeLine 1 (w y))
 let g:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
 let Y:=fderiv ℝ (fun a:ℝ×Ω=>e (P (orientedStationaryTime up a.1) (e.symm a.2))) (0,y) (1,0)
 let pot:=horizon (e.symm y)
 let h:=actualExtremeSharpCanonicalAngularWeight s (g Y Y) pot.1 pot.2.1 pot.2.2 * Γ (e.symm y)
 have accepted:=pass r hr s hs (r*T) (1,y) ⟨Set.mem_singleton _,hy⟩
 have error:|B (J r z) dy dy-E0|≤L*r:=accepted.2.1
 have price:B (J r z) dy dy≤ -m:=accepted.2.2.1
 have md:MDifferentiableAt NativeSpaceTimeModel STModel (J r) z:=by
   by_contra hn
   have zero:dy=0:=by dsimp only [dy];rw [mfderiv_zero_of_not_mdifferentiableAt hn];rfl
   rw [zero] at price
   simp only [map_zero,ContinuousLinearMap.zero_apply] at price
   linarith only [price,mp]
 have ev:=the_same_extreme_scaled_event_and_its_full_unscaled_terminal_writer_send_their_respective_time_minus_drift_vectors_to_exactly_the_same_original_physical_tangent_after_the_true_scale j Γ Φ i r hr.1 (r*T) 1 y (w y)
 have qp:(r*T)/r=T:=by field_simp [hr.1.ne']
 have same:J r z=J 1 q:=by simpa only [qp,mul_one,J,q,z,v] using ev.1
 let F:E→E→L[ℝ]E:=fun w=>mfderiv NativeSpaceTimeModel STModel (J 1) w
 have he:F (v ((r*T)/r) (r*1) y) (originalSharpExtremeTimeMinusDriftTangent (r*1) (w y))=r • (dy:E):=ev.2 md
 have sameT:vu=r • dy:=by
   change F (v T r y) (originalSharpExtremeTimeMinusDriftTangent r (w y))=r • (dy:E)
   simpa only [qp,mul_one] using he
 have cost:B (J 1 q) vu vu=r^2*B (J r z) dy dy:=by
   rw [sameT,←same];simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul];ring
 have zr:axisRead 1 z=1:=by simp [z,v,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 have za:chargedGaussianAngleProjection z=y:=by ext <;>simp [z,v,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
 have lim:=the_same_actual_canonical_extreme_model_has_its_physical_negative_time_minus_drift_line_with_exact_square_everywhere_in_the_true_co_rotating_launch_room A (fun i=>(owns i).1) Γ gp horizon P up i s hs z (by rw [zr];norm_num) (by rw [za];exact sub hy)
 have exactM:E0= -h:=by simpa only [E0,h,g,Y,pot,w,e,zr,za,one_pow,mul_one] using lim.2.1
 have negative:E0<0:=accepted.2.2.2
 have hp:0<h:=by rw [exactM] at negative;linarith only [negative]
 change 0<h ∧ |B (J 1 q) vu vu- -h*r^2|≤L*r^3 ∧ B (J 1 q) vu vu≤ -m*r^2
 refine ⟨hp,?_,?_⟩
 · rw [cost,←exactM,show r^2*B (J r z) dy dy-E0*r^2=r^2*(B (J r z) dy dy-E0) by ring,abs_mul,abs_of_nonneg (sq_nonneg r)]
   exact (mul_le_mul_of_nonneg_left error (sq_nonneg r)).trans_eq (by ring)
 · rw [cost];exact (mul_le_mul_of_nonneg_left price (sq_nonneg r)).trans_eq (by ring)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_literal_unscaled_extreme_stationary_physical_time_minus_radius_times_its_original_angular_drift_has_the_actual_model_square_to_cubic_error_and_a_strict_quadratic_timelike_gap_at_all_times_over_the_whole_Ernst_interval
