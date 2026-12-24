import C30RSeatEndsTheSameUncutExtremeEndRetainsBothTruePowerGraphCurvatureSignsAtAllStationaryTimesOnOneFiniteAtlasOfItsOriginalLaunchAnglesAndEverySufficientlySmallIntrinsicRadius
import C30RSeatEndsEachUnchangedRetainedPointOfTheActualExtremeEndHasItsTrueUnitRatioSpacetimeReaderAtItsOwnPhysicalRadiusAndEveryRealTimeOnAnOpenFourRoomOfTheOriginalCollarR2
import C30RSeatEndsOneUniformLateDepthAdmitsTheRealChargedGaussianRadiusAlongTheWholeMovingAngularBodyAtEveryPhysicalStationaryTime
import C30RSeatEndsTheGenuineScaledChargedExtremeEndHasAnExplicitInverseInEachInstalledSignedSwitchChartAndReadsTheSamePhysicalEventOnItsWholePositiveRatioWindowR3
import C30RSeatEndsEveryActualClosedInnerSwitchPointHasItsGenuineSignedPageRatioInOneFixedCompactTimeZeroWindowAndShrinksIntoTheOriginalPhysicalNormalRoomR2
import C30RSeatEndsEveryRealCanonicalClosedSwitchOfTheSameGenuineCofinalDegenerateHorizonHasOneUniformRadiusForTheTrueGraphPressuresAndBothPhysicalPowerBarrierMeanCurvatureSignsR2

namespace EMClassification.C30RSeatEnds
open Tod3.StationaryTransform
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
variable {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
theorem the_unmodified_extreme_end_furnishes_at_every_genuine_orbit_point_and_all_stationary_times_one_of_its_own_finite_writers_with_its_actual_two_barrier_curvatures_and_an_open_germ_to_the_same_uncut_region
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(e:OpenPartialHomeomorph Q (ℝ×C))
 (V:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
 (σ l η:ℝ)(ep:0<η)(gpos:∀y,0<Γ y)(sg:σ^2=1)(gs:Continuous Γ)(pc:Continuous (fun t:ℝ×C=>P.eval t.1 t.2))
 (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
 (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
 [CompactSpace C](L p:ℝ)(room:C→Set Ω)(jet:C→Set Ω→ℝ→ℝ→Prop)
 (uniform:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:C=>chartAt Ω k) (fun _=>univ) room
   (fun k U d m=>OriginalCanonicalUncutExtremePowerPriceAt (fun ε s=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent V k Γ Φ ε) (c30rGlobalSharpTensor Qe s)) (Icc (1/2:ℝ) 1 ×ˢU) p L d m) jet):
 ∃(F:Finset C)(δ m₀:ℝ),0<δ ∧ 0<m₀ ∧
 ∀(q:Q)(qe:q∈e.source)(O:Set Q)(oo:IsOpen O)(qo:q∈O)(T:ℝ),
 Real.exp (-(e q).1)<δ → ∃k∈F,
 let old:=(e q).2
 let ε:=Real.exp (-(e q).1)
 let a:=c30rTod5CanonicalTravelSlots
 let c:=chartAt Ω k
 let z:=a.symm (σ*ε*T,(1:ℝ),c (P.eval (σ*T) old))
 let r:=fun w:E=>ε*(a w).2.1
 let t:=fun w:E=>σ*(a w).1/ε
 let y:=fun w:E=>P.eval (-(σ*t w)) (c.symm (a w).2.2)
 let uri:=fun w:E=>(-Real.log (r w),y w)
 let orbit:=fun w:E=>e.symm (uri w)
 let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
 let slope:=fun (u:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5DegenerateScaledPowerSlope L p u (w 1) else 0
 (∀s∈Icc (0:ℝ) 1,let g:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s);let u:=ε^(1-p)
 (g z).det<0 ∧ 0<stationaryGraphPressure g (slope u) z ∧ 0<stationaryGraphPressure g (slope (-u)) z ∧
 chartVectorDivergence g (stationaryGraphNormalCoord g (slope u)) z≤ -(m₀*u) ∧
 m₀*u≤chartVectorDivergence g (stationaryGraphNormalCoord g (slope (-u))) z) ∧
 t z=T ∧ r z=ε ∧ uri z=e q ∧ orbit z=q ∧ X z=(N.product (T,q)).val ∧
 (∀w:E,HasFDerivAt t ((σ/ε) • axisRead 0) w) ∧ (∀w:E,HasFDerivAt r (ε • axisRead 1) w) ∧
 ∀ᶠ w in 𝓝 z,orbit w∈O ∧ (a w).2.2∈c.target ∧ 0<r w ∧ l < -Real.log (r w) ∧
   (e (orbit w))=uri w ∧ X w=(N.product (t w,orbit w)).val:=by
 classical
 obtain ⟨d,dp,admit⟩:=a_single_late_hit_of_the_original_compact_extreme_horizon_controls_the_physical_Gaussian_radius_and_the_true_log_cut_on_both_closed_edges_without_bounding_the_time Γ gs gpos η l ep
 obtain ⟨F,K,δ,m₀,B,dp',mp,_,cover,pay⟩:=uniform
 refine ⟨F,min δ d,m₀,lt_min dp' dp,mp,?_⟩
 intro q qe O oo qo T late
 obtain ⟨k,kf,kin⟩:=cover (P.eval (σ*T) (e q).2)
 obtain ⟨_,src,_,_,rp,m,_,_,dr,mm,_,_,pow,_⟩:=pay k kf
 refine ⟨k,kf,?_⟩
 intro old ε a c z r t y uri orbit X slope
 have epos:0<ε:=Real.exp_pos _
 have ok:=admit ε ⟨epos,late.trans_le (min_le_right _ _)⟩ ε ⟨by linarith,le_rfl⟩ old
 have deep:l<(e q).1:=by simpa only [ε,Real.log_exp,neg_neg] using ok.1
 have near:P.eval (σ*T) old∈c.source:=(src kin).1
 have actual:=the_actual_retained_degenerate_point_on_its_original_material_orbit_has_a_true_open_unit_ratio_four_dimensional_reader_in_the_same_unmodified_region_at_every_unbounded_stationary_time N e q qe O oo qo V Γ Φ P σ l η T sg gs pc invP invΦ comm flight event k near deep ok.2
 refine ⟨?_,actual⟩
 intro s hs
 have slots:a z=(σ*ε*T,(1:ℝ),c (P.eval (σ*T) old)):=a.apply_symm_apply _
 have win:((axisRead 1).prod chargedGaussianAngleProjection) z∈Icc (1/2:ℝ) 1 ×ˢ(c '' K k):=by
   change (a z).2∈_
   rw [slots]
   exact ⟨⟨by norm_num,le_rfl⟩,⟨_,kin,rfl⟩⟩
 obtain ⟨det,hp,hm,upper,lower⟩:=pow ε ⟨epos,(late.trans_le (min_le_left _ _)).trans_le dr⟩ s hs z win
 have cmp:m₀*ε^(1-p)≤m*ε^(1-p):=mul_le_mul_of_nonneg_right mm (Real.rpow_nonneg epos.le _)
 exact ⟨det,hp,hm,(show _≤ -(m*ε^(1-p)) by simpa only [neg_mul] using upper).trans (neg_le_neg cmp),cmp.trans lower⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_unmodified_extreme_end_furnishes_at_every_genuine_orbit_point_and_all_stationary_times_one_of_its_own_finite_writers_with_its_actual_two_barrier_curvatures_and_an_open_germ_to_the_same_uncut_region
