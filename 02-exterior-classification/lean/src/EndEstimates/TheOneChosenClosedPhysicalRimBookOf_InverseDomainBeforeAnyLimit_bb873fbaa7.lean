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

private theorem theTrueSignedMetricChooserAlsoRetainsItsWholePhysicalHalfBallInTheProducedAngularDomain
 (Q H:ℝ→Cov2)(U₀:Opens E)(y:Ω)(O:Opens Ω)(yo:y∈O)(μ ν:ℝ)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q H U₀
   (c30rTod6ActualRegularAngularPoint (0,y)) μ ν)
 (dmax cap B m:ℝ)(dp:0<dmax)(cp:0<cap)(bp:0≤B)(pm:0<m)(L:NNReal)(c:ℝ)(ic:c∈I₀)
 (tb fb gb ab:ℝ)(tp:0≤tb)(fp:0≤fb)(gp:0≤gb)(ap:0≤ab):
 let z:=c30rTod6ActualRegularAngularPoint (0,y)
 let k:=1-Real.exp (-2*B)
 let K:=fun t=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q t)
 ∃(W:Opens E)(A:C30RTod6OneClosedPhysicalRimRoom)(O₁:Opens Ω)(δ b:ℝ),
 y∈O₁ ∧ (O₁:Set Ω)⊆O ∧ 0<δ ∧ δ<cap ∧ 0<b ∧ b<dmax ∧ A.d<b ∧
 c30rTod6MeasuredClosedPhysicalChart Q H μ ν U₀ W ∧ A.G=K ∧ A.U=I₀×ˢ(W:Set E) ∧
 A.c=c ∧ A.z=z ∧ A.boost=tb ∧ A.factor=fb ∧ A.gravity=gb ∧ A.spin=ab ∧
 MapsTo c30rTod6TrueRegularSpatialFoot (ball z b∩actualGraphFaceHalf) (Ioo (0:ℝ) (δ/2)×ˢ(O₁:Set Ω)) ∧
 ∀(s:ℕ→ℝ)(s₀:ℝ),Tendsto s atTop (𝓝 s₀)→s₀∈I₀→(∀ᶠ j in atTop,s j∈I₀)→
 ∀(t:ℕ→P→ℝ)(w:P→ℝ),
 let U:Set P:=Ioo (0:ℝ) cap×ˢ(O:Set Ω)
 let Z:=fun (u:P→ℝ)(p:P)=>c30rTod6ActualBoostedMeridianRead (u p) p
 let Vleg:=fun (f:P→ℝ)(p:P)=>c30rTod5CanonicalTravelSlots.symm
    (Real.sinh (f p)+p.1*Real.cosh (f p)*deriv (fun r=>f (r,p.2)) p.1,
     Real.cosh (f p)+p.1*Real.sinh (f p)*deriv (fun r=>f (r,p.2)) p.1,(0:Ω))
 ContDiffOn ℝ ∞ w U→
 (∀p∈U,Tendsto (fun n=>t n p) atTop (𝓝 (w p)) ∧
    Tendsto (fun j=>deriv (fun r=>t j (r,p.2)) p.1) atTop (𝓝 (deriv (fun r=>w (r,p.2)) p.1)))→
 (∀p∈U,∀ᶠ j in atTop,|t j p|≤B ∧ 0≤chartB (K (s j)) (Z (t j) p) (Vleg (t j) p) (Vleg (t j) p))→
 c30rTod6OneTrueLimitAndItsOwnSignedBookOnThePhysicalAngularHalfCollar K s₀ w O₁ δ k m L z b A:=by
 intro z k K
 have kn:0≤k:=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [bp]))
 have kt:k<1:=sub_lt_self _ (Real.exp_pos _)
 obtain ⟨W₁,A₁,center,firstRoom,_⟩:=
   geom dmax k m dp kn kt pm L c ic tb fb gb ab tp fp gp ap
 obtain ⟨O₁,δ,here,sub,δp,δc,tube,d,pd,dlt,foot⟩:=
   c30rTod6_one_bounded_physical_boost_and_one_original_open_signed_room_give_both_the_punctured_angular_domain_and_the_eventual_regular_ball_without_a_domain_matching_hypothesis W₁ y O yo B cap dmax cp dp center
 obtain ⟨W,A,b,pb,bd,roomWidth,secondRoom,AG,AU,AC,AZ,at_,af,ag,aa,run⟩:=
   c30rTod6_the_actual_spacelike_unfilled_angular_meridian_selects_its_own_genuine_signed_half_book_and_all_true_positive_cut_germs_with_their_radial_derivatives_before_any_observer_is_chosen Q H U₀ z μ ν geom d B m pd bp pm L c ic tb fb gb ab tp fp gp ap
 refine ⟨W,A,O₁,δ,b,here,sub,δp,δc,pb,bd.trans dlt,roomWidth,secondRoom,AG,AU,AC,AZ,at_,af,ag,aa,foot b bd.le,?_⟩
 intro s s₀ sc hs sn t w U Z Vleg smooth conv measurable
 let D:Set P:=Ioo (0:ℝ) δ×ˢ(O₁:Set Ω)
 have shrink:D⊆U:=fun p hp=>⟨⟨hp.1.1,hp.1.2.trans δc⟩,sub hp.2⟩
 have inW(p:P)(hp:p∈D):c30rTod6ActualBoostedMeridianRead (w p) p∈W₁:=by
   have wb:|w p|≤B:=le_of_tendsto (conv p (shrink hp)).1.abs ((measurable p (shrink hp)).mono (fun j hj=>hj.1))
   exact tube p.1 hp.1 p.2 hp.2 (w p) wb
 exact run W₁ firstRoom s s₀ sc hs sn O₁ O₁.isOpen δ δp t w (smooth.mono shrink)
  (fun p hp=>conv p (shrink hp)) (fun p hp=>measurable p (shrink hp)) inW (foot b bd.le)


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
theorem c30rTod6_one_angularly_fixed_true_end_chamber_for_all_receding_maximal_zeros_keeps_the_entire_physical_half_ball_inside_its_own_regular_inverse_chart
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
 MapsTo c30rTod6TrueRegularSpatialFoot (ball z b∩actualGraphFaceHalf) (Ioo (0:ℝ) (r/2)×ˢ(small:Set Ω)) ∧
 ∀(D:Opens V),MapsTo C U D→∀(s:ℕ→ℝ)(h:ℕ→V→ℝ)
 (S:C30RTod6OriginalUncutPhysicalFillingGeometry G s h)
 (δ:ℝ)(a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s h),
 (∀n,s n∈I₀)→(⋃j:ℕ,ball (a j).z (a j).R)=(D:Set V)→(∀j,(a j).H=B)→
 (∀K:Set V,IsCompact K→K⊆D→∀ᶠ n in atTop,K⊆S.uncut n)→
 ∀(d:ℕ→ℕ)(s₀:ℝ)(h₀:V→ℝ),StrictMono d→Tendsto (fun n=>s (d n)) atTop (𝓝 s₀)→s₀∈I₀→
 ContDiffOn ℝ ∞ h₀ D→(∀x∈D,Tendsto (fun n=>actualGraphFullJetDisplay (h (d n)) x) atTop (𝓝 (actualGraphFullJetDisplay h₀ x)))→
 c30rTod6OneTrueLimitAndItsOwnSignedBookOnThePhysicalAngularHalfCollar K s₀ (fun p:P=>κ*h₀ (C p)) small r (1-Real.exp (-2*(κ*B))) m L z b A:=by
 intro z K G C U flight inPatch
 obtain ⟨W,A,small,r,b,ys,os,rp,rc,bp,bd,ad,room,ag,au,ac,az,at_,af,ak,av,footPaid,build⟩:=
   theTrueSignedMetricChooserAlsoRetainsItsWholePhysicalHalfBallInTheProducedAngularDomain
   Q (fun s=>restMassActualNativeSpacetimeTensorPull X (g s)) raw y O yo μ ν geom dmax cap (κ*B) m dp cp (mul_nonneg kp.le bn) pm L c ic tb fb gb ab tp fp gp ap
 refine ⟨W,A,small,r,b,ys,os,rp,rc,bp,bd,ad,room,ag,au,ac,az,at_,af,ak,av,footPaid,?_⟩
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
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_angularly_fixed_true_end_chamber_for_all_receding_maximal_zeros_keeps_the_entire_physical_half_ball_inside_its_own_regular_inverse_chart
