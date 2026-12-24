import C30RTod6TheRealCompactFillingItselfMakesTheUnscaledRadialLegOfItsTrueBoostedMeridianSpacelikeOnEveryUnchangedPositiveEndPage
import C30RTod6TrueLocalCompactnessForPhysicalMeridiansAlreadyPicksBothItsHyperbolicDomainAndSignedGraphRoomOnTheOriginalPositiveEndBeforeChoosingLimitObservers
import C30RTod6EveryLateOriginalCompactSharpSolveRegistersItsCompleteGeometricAnnulusBookAndExactPhysicalRoofForTheFixedPositiveRimComparisonWithoutExternalObserversOrAnUndeformedDensity
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)
local notation "I₀"=>Icc (0:ℝ) 1

private theorem c30rTod6ActualRindlerMeridianRadialChain
 (κ ε:ℝ)(y:Ω)(f:V→ℝ)(p:P):
 let L:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 let C:=fun a:P=>L (a-(0,y))
 DifferentiableAt ℝ f (C p)→
 deriv (fun a:ℝ=>κ*f (C (a,p.2))) p.1=κ*(ε⁻¹*fderiv ℝ f (C p) (endUnitAxis 0)):=by
 intro L C df
 have pair : HasDerivAt (fun a:ℝ=>((a,p.2):P)) (1,0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
 have dc : HasDerivAt (fun a:ℝ=>C (a,p.2)) (L (1,0)) p.1 := L.hasFDerivAt.comp_hasDerivAt p.1 (pair.sub_const ((0,y):P))
 have comp : HasDerivAt (fun a:ℝ=>f (C (a,p.2))) (fderiv ℝ f (C p) (L (1,0))) p.1 := df.hasFDerivAt.comp_hasDerivAt p.1 dc
 have a := (comp.const_mul κ).deriv
 have axis : L (1,0)=ε⁻¹ • endUnitAxis 0 := by simp [L,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply]
 simpa only [axis,map_smul,smul_eq_mul,Pi.mul_apply] using a

/-- Choose a genuine regular half-room before either the late compact zeros or
the parameter limit. A smooth slope-jet cluster of those very zeros supplies the
actual radial spacelike inequality itself and hence its single-valued regular
meridian inverse on the whole half-collar. No meridian Jacobian, pre-existing
regular height, or limiting normal is an input. -/
theorem c30rTod6_the_measured_annuli_of_the_original_compact_filling_zeros_force_their_own_radially_invertible_positive_limit_on_one_fixed_signed_angular_and_parameter_room
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(g:ℝ→MetricField M)(Q:ℝ→Cov2)(raw:Opens E)(y:Ω)(O:Opens Ω)(yo:y∈O)
 (μ ν κ ε B:ℝ)(kp:0<κ)(ep:0<ε)(bn:0≤B)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q (fun s=>restMassActualNativeSpacetimeTensorPull X (g s)) raw
   (c30rTod6ActualRegularAngularPoint (0,y)) μ ν)
 (trueEq:∀s∈I₀,EqOn (Q s) (restMassActualNativeSpacetimeTensorPull X (g s)) (c30rTod6GenuineTwoOpenPositiveAxes raw))
 (dmax cap m:ℝ)(dp:0<dmax)(cp:0<cap)(pm:0<m)(L:NNReal)(c:ℝ)(ic:c∈I₀)
 (tb fb gb ab:ℝ)(tp:0≤tb)(fp:0≤fb)(gp:0≤gb)(ap:0≤ab):
 let z:=c30rTod6ActualRegularAngularPoint (0,y)
 let K:=fun t=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q t)
 let G:=fun t=>c30rTod6OriginalPhysicalPositiveZoom X (g t) μ ν κ ε y
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let U:Set P:=Ioo (0:ℝ) cap×ˢ(O:Set Ω)
 let flight:=fun (r:ℝ)(p:P)=>c30rTod6PhysicalNullRelabel μ ν
  (c30rTod5ActualRegularPositiveFiniteZoom κ ε y (actualAxisRepack.symm (r,C p)))
 (∀p∈U,∀t:ℝ,|t|≤B→flight t p∈c30rTod6GenuineTwoOpenPositiveAxes raw)→
 ∃(W:Opens E)(A:C30RTod6OneClosedPhysicalRimRoom)(small:Opens Ω)(r b:ℝ),
 y∈small ∧ (small:Set Ω)⊆O ∧ 0<r ∧ r<cap ∧ 0<b ∧ b<dmax ∧ A.d<b ∧
 c30rTod6MeasuredClosedPhysicalChart Q (fun s=>restMassActualNativeSpacetimeTensorPull X (g s)) μ ν raw W ∧
 A.G=K ∧ A.U=I₀×ˢ(W:Set E) ∧ A.c=c ∧ A.z=z ∧ A.boost=tb ∧ A.factor=fb ∧ A.gravity=gb ∧ A.spin=ab ∧
 ∀(D:Opens V),MapsTo C U D→∀(s:ℕ→ℝ)(h:ℕ→V→ℝ)
 (S:C30RTod6OriginalUncutPhysicalFillingGeometry G s h)
 (δ:ℝ)(a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s h),
 (∀n,s n∈I₀)→(⋃j:ℕ,ball (a j).z (a j).R)=(D:Set V)→(∀j,(a j).H=B)→
 (∀K:Set V,IsCompact K→K⊆D→∀ᶠ n in atTop,K⊆S.uncut n)→
 ∀(d:ℕ→ℕ)(s₀:ℝ)(h₀:V→ℝ),StrictMono d→Tendsto (fun n=>s (d n)) atTop (𝓝 s₀)→s₀∈I₀→
 ContDiffOn ℝ ∞ h₀ D→(∀x∈D,Tendsto (fun n=>actualGraphFullJetDisplay (h (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay h₀ x)))→
 c30rTod6OneTrueLimitAndItsOwnSignedBookOnThePhysicalAngularHalfCollar K s₀ (fun p:P=>κ*h₀ (C p)) small r (1-Real.exp (-2*(κ*B))) m L z b A:=by
 intro z K G C U flight inPatch
 obtain ⟨W,A,small,r,b,ys,os,rp,rc,bp,bd,ad,room,ag,au,ac,az,at_,af,ak,av,build⟩:=
   c30rTod6_the_actual_punctured_fillings_in_their_single_physical_end_own_both_regular_and_hyperbolic_subdomains_and_the_true_signed_height_and_radial_jacobian_of_the_same_limiting_event_germs
   Q (fun s=>restMassActualNativeSpacetimeTensorPull X (g s)) raw y O yo μ ν geom dmax cap (κ*B) m dp cp (mul_nonneg kp.le bn) pm L c ic tb fb gb ab tp fp gp ap
 refine ⟨W,A,small,r,b,ys,os,rp,rc,bp,bd,ad,room,ag,au,ac,az,at_,af,ak,av,?_⟩
 intro D maps s h S δ a sp cover aH exhaust d s₀ h₀ dm sc hs smooth jets
 let w:=fun p:P=>κ*h₀ (C p)
 let t:=fun n (p:P)=>κ*h (d n) (C p)
 let LL:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 have cs : ContDiff ℝ ∞ C := LL.contDiff.comp (contDiff_id.sub contDiff_const)
 have sw:ContDiffOn ℝ ∞ w U:=contDiffOn_const.mul (smooth.comp cs.contDiffOn maps)
 have late(p:P)(hp:p∈U):∀ᶠ n in atTop,C p∈S.uncut (d n):=by
   have sub : ({C p}:Set V)⊆(D:Set V):=singleton_subset_iff.mpr (maps hp)
   exact ((dm.tendsto_atTop.eventually (exhaust _ isCompact_singleton sub))).mono (fun n hn=>hn (mem_singleton _))
 have prices(p:P)(hp:p∈U):∀ᶠ n in atTop,|h (d n) (C p)|≤B:=by
   have mbr:C p∈⋃k:ℕ,ball (a k).z (a k).R:=cover.symm ▸ maps hp
   obtain ⟨k,mk⟩:=mem_iUnion.mp mbr
   have big : C p∈ball (a k).z (2*(a k).R):=(ball_subset_ball (by linarith only [(a k).rp])) mk
   filter_upwards [dm.tendsto_atTop.eventually_ge_atTop (a k).first] with n hn
   exact ((a k).height _ hn _ big).trans_eq (aH k)
 apply build (fun n=>s (d n)) s₀ sc hs (Eventually.of_forall (fun n=>sp (d n))) t w sw
 · intro p hp
   let x:=C p
   have jlim:=jets x (maps hp)
   have val : Continuous (fun J:ActualGraphFullJet=>J.2.1) := continuous_fst.comp continuous_snd
   have slot : Continuous (fun J:ActualGraphFullJet=>J.2.2 (0:Ix3)) := (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) (0:Ix3)).comp (continuous_snd.comp continuous_snd)
   have hv : Tendsto (fun n=>h (d n) x) atTop (𝓝 (h₀ x)) := val.continuousAt.tendsto.comp jlim
   have hd : Tendsto (fun n=>fderiv ℝ (h (d n)) x (endUnitAxis 0)) atTop (𝓝 (fderiv ℝ h₀ x (endUnitAxis 0))) := by
     have jet₀ : Tendsto (fun n=>(actualGraphFullJetDisplay (h (d n)) x).2.2 (0:Ix3)) atTop
       (𝓝 ((actualGraphFullJetDisplay h₀ x).2.2 (0:Ix3))) := slot.continuousAt.tendsto.comp jlim
     simpa only [actualGraph_same_regraph_actual_slope_in_Appendix_axis] using jet₀
   have df : DifferentiableAt ℝ h₀ x:=(smooth.contDiffAt (D.isOpen.mem_nhds (maps hp))).differentiableAt (by simp)
   constructor
   · exact tendsto_const_nhds.mul hv
   · rw [show deriv (fun a:ℝ=>w (a,p.2)) p.1=κ*(ε⁻¹*fderiv ℝ h₀ x (endUnitAxis 0)) from c30rTod6ActualRindlerMeridianRadialChain κ ε y h₀ p df]
     refine (tendsto_const_nhds.mul (tendsto_const_nhds.mul hd)).congr' ?_
     filter_upwards [late p hp] with n hn
     have df' : DifferentiableAt ℝ (h (d n)) x:=((S.graphS _).contDiffAt ((S.openUncut _).mem_nhds hn)).differentiableAt (by simp)
     exact (c30rTod6ActualRindlerMeridianRadialChain κ ε y (h (d n)) p df').symm
 · intro p hp
   filter_upwards [late p hp,prices p hp] with n ln pn
   have unscaled:=c30rTod6_the_actual_original_positive_compact_filling_pays_the_spacelike_radial_test_of_its_own_regular_meridian_at_each_physically_uncut_point
      X g Q μ ν κ ε kp ep y s h S (d n) p (c30rTod6GenuineTwoOpenPositiveAxes raw) ln (inPatch p hp _ pn) (trueEq _ (sp _))
   rw [c30rTod6_the_true_scaled_regular_metric_read_by_the_physical_rim_is_the_actual_coordinate_pull_of_those_same_two_null_rulers] at unscaled
   refine ⟨?_,unscaled⟩
   change |κ*h (d n) (C p)|≤κ*B
   rw [abs_mul,abs_of_pos kp]
   exact mul_le_mul_of_nonneg_left pn kp.le

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_measured_annuli_of_the_original_compact_filling_zeros_force_their_own_radially_invertible_positive_limit_on_one_fixed_signed_angular_and_parameter_room
