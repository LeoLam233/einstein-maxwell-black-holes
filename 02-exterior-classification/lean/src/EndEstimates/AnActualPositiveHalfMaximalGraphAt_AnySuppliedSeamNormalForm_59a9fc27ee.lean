import C30RTod6TheTrueSignedComparisonHeightTrapPaysOneUniformPositiveNativePressureForEveryNearbyAngularFootOfTheSameActualEndAndAllClosedParametersWithoutASecondExactAxisGram
import C30RTod6TheSamePuncturedComparisonLimitBuildsItsRealReflectedHalfGraphFromOnlyTheTrueSeamPressureOfTrappedJetsWithoutIndependentStaticFormsAtEveryAngle
import C30RTod6EachActualPositiveGravityMarkOfTheOriginalClassifiedSystemHasOneGenuineCommonRegularLorentzRoomForTheWholeClosedPhysicalIntervalInBothItsTrueNullRulers
import C30RTod6TheGenuinePositiveComparisonLimitPaysItsOwnWholeWeakAndReflectedSignedGraphFromItsTrueRegularGeometryWithNoSuppliedEquationOrArtificialTrace
namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

private theorem tod6_same_strictly_positive_real_graph_has_one_pressure_in_both_native_displays
 (G:Cov2)(v:V→ℝ)(x:V):
 actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay v x)=
 stationaryGraphPressure G (actualGraphVerticalPhysicalSlope v) (actualGraphTiltedRepackImmersion v x):=by
 let j:=actualGraphFullJetDisplay v x
 let z:=actualGraphTiltedRepackImmersion v x
 have evt:actualGraphNativeFullJetEvent j=z:=rfl
 have slope(i:Ix3):actualGraphVerticalPhysicalSlope v z i=j.2.2 i:=by
   change (horizonWrittenDualVector (fderiv ℝ v (actualAxisRepack (actualAxisRepack.symm (v x,x))).2)) i=_
   rw [ContinuousLinearEquiv.apply_symm_apply];rfl
 change actualGraphNativeFullJetPressure G j=_
 unfold actualGraphNativeFullJetPressure
 rw [evt]
 change _=stationaryGraphPressure G (actualGraphVerticalPhysicalSlope v) z
 unfold stationaryGraphPressure
 simp only [slope]

private theorem tod6_weak_tests_only_read_original_full_jets_on_their_true_compact_support
 (G:Cov2)(b v:V→ℝ)(φ:V→ℝ)
 (jets:∀x∈tsupport φ,actualGraphFullJetDisplay b x=actualGraphFullJetDisplay v x):
 (∫x,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay b y))
  (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay b) φ x)=
 (∫x,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay v y))
  (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay v) φ x):=by
 apply integral_congr_ae
 apply Filter.Eventually.of_forall
 intro x
 by_cases inside:x∈tsupport φ
 · unfold stationaryGraphWeakIntegrand
   simp only [Function.comp_apply,jets x inside]
 · have val:φ x=0:=image_eq_zero_of_notMem_tsupport inside
   have der(i:Ix3):fderiv ℝ φ x (endUnitAxis i)=0:=image_eq_zero_of_notMem_tsupport
     (f:=fun z=>fderiv ℝ φ z (endUnitAxis i)) (fun hz=>inside ((tsupport_fderiv_apply_subset ℝ (endUnitAxis i)) hz))
   simp only [stationaryGraphWeakIntegrand,val,der,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,sub_zero]

private theorem tod6_native_positive_half_gauge_pays_its_own_tests_at_every_compact_support
 (G:Cov2)(v:V→ℝ)(D:Opens V)(W:Opens E)
 (gs:∀i k,ContDiffOn ℝ ∞ (fun y=>G y i k) W)
 (gd:∀y∈W,(G y).det<0)(gy:∀y∈W,(G y).transpose=G y)
 (gl:∀y∈W,∃A:E≃L[ℝ]E,∀a b,chartB G y a b=graphMinkowskiPair (A a) (A b))
 (vs:ContDiffOn ℝ 2 v D):
 let j:=actualGraphTiltedRepackImmersion v
 let p:=actualGraphVerticalPhysicalSlope v
 let N:=stationaryGraphNormalCoord G p
 MapsTo j D W→(∀x∈D,0<stationaryGraphPressure G p (j x))→
 (∀x∈D,∀a,chartB G (j x) (N (j x)) (fderiv ℝ j x a)=0)→
 (∀x∈D,actualGraphImmersionMaximalGauge G j (N∘j) x=0)→
 ∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆D→
 (∫x,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay v y))
  (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay v) φ x)=0:=by
 intro j p N maps pos orth gauge
 have div:=c30rTod6_the_same_original_finite_graph_normal_and_geometric_zero_gauge_pay_the_spacetime_divergence_of_its_own_explicit_extension_on_the_entire_positive_half
   G v D W gs gd gy gl vs maps pos orth gauge
 exact (c30rTod6_the_same_original_normal_with_zero_spacetime_divergence_gives_the_full_nonstationary_graph_equation_and_the_compact_weak_test_in_its_own_chart G v D W gs gd gy vs maps pos div).2

local notation "P"=>Icc (0:ℝ) 1

private theorem sameTrueCoframe (K:Cov2)(p:E)(hs:(K p).transpose=K p)(u v:E):
 chartB K p u v=actualFillingPair4 (K p) u v:=by
 rw [chartB_eval,actualFillingPair4]
 simp only [Finset.sum_mul]
 conv_rhs => rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 have swap:K p j i=K p i j:=congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) hs
 rw [swap];ring

private theorem chartContainsLinearTrap (W:Opens E)(z:V)(z₀:z 0=0)(here:actualAxisRepack.symm (0,z)∈W)(k:ℝ)(kn:0≤k):
 ∃b>0,∀x∈ball z b,∀h:ℝ,|h|≤k*|x 0|→actualAxisRepack.symm (h,x)∈W:=by
 let F:ℝ×V→E:=fun y=>actualAxisRepack.symm (y.1*y.2 0,y.2)
 have sp:Continuous (fun y:ℝ×V=>y.2 0):=(PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0).comp continuous_snd
 have fc:Continuous F:=actualAxisRepack.symm.continuous.comp ((continuous_fst.mul sp).prodMk continuous_snd)
 have inc:(Icc (-k) k)×ˢ({z}:Set V)⊆F ⁻¹' (W:Set E):=by
   rintro ⟨a,x⟩ ⟨_,hz⟩
   have e:x=z:=hz
   subst x
   change actualAxisRepack.symm (a*z 0,z)∈W
   rwa [z₀,mul_zero]
 obtain ⟨S,T,_,ot,left,right,box⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton (W.isOpen.preimage fc) inc
 obtain ⟨b,bp,sub⟩:=Metric.mem_nhds_iff.mp (ot.mem_nhds (right (mem_singleton z)))
 refine ⟨b,bp,?_⟩
 intro x hx h bound
 have get(a:ℝ)(ha:a∈Icc (-k) k):actualAxisRepack.symm (a*x 0,x)∈W:=box (show (a,x)∈S×ˢT from ⟨left ha,sub hx⟩)
 by_cases ex:x 0=0
 · have v:|h|≤0:=by simpa only [ex,abs_zero,mul_zero] using bound
   have vh:h=0:=abs_eq_zero.mp (le_antisymm v (abs_nonneg _))
   simpa only [vh,zero_mul] using get 0 (abs_le.mp (show |(0:ℝ)|≤k by simpa using kn))
 · have a:|h/x 0|≤k:=by rw [abs_div];exact (div_le_iff₀ (abs_pos.mpr ex)).mpr bound
   simpa only [div_mul_cancel₀ _ ex] using get (h/x 0) (abs_le.mp a)

/-- Names the physical metric, the stock signed Lorentz frame and two
null units on exactly the very same W on which the returned half graph lives. -/
def c30rTod6MeasuredClosedPhysicalChart (Q H:ℝ→Cov2)(μ ν:ℝ)(U W:Opens E):Prop:=
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let B:=fun s=>actualCoordinatePull F (Q s)
 (W:Set E)⊆F ⁻¹' (U:Set E) ∧
 (∀i j:Ix4,ContDiffOn ℝ ∞ (fun w:ℝ×E=>B (c30rTod6ClosedPhysicalClock w.1) w.2 i j) (Prod.snd ⁻¹' (W:Set E))) ∧
 ∀s∈P,actualGraphFaceMetricPull (B s)=B s ∧
 ∀z∈W,(B s z).det<0 ∧ B s z 0 0<0 ∧ ((B s z)⁻¹) 0 0<0 ∧ (B s z).transpose=B s z ∧
 (∃J:E≃L[ℝ]E,∀u v,actualFillingPair4 (B s z) u v=graphMinkowskiPair (J u) (J v)) ∧
 (0<F z 0→0<F z 1→B s z=actualCoordinatePull F (H s) z)

/-- The actual positive geometric equation and height trap give the signed
family at its real physical parameter. The radius, strict seam pressure,
tube for all trapped graph events, negative time, and Lorentz frames on
the entire room are all obtained here. No estimate from a different
angle or a fictitious exterior point is an input. -/
theorem c30rTod6_the_lorentz_and_true_jet_rooms_of_the_same_physical_wedge_pay_the_actual_reflected_limit_its_entire_half_graph_directly_from_its_measured_positive_maximal_geometry
 (Q H:ℝ→Cov2)(U:Opens E)(z:V)(z0:z 0=0)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (wedge:C30RTod6ClosedRegularWedge Q H μ ν (actualAxisRepack.symm (0,z)) U)
 (native:c30rTod6NativeFullCoefficientChamber Q (actualAxisRepack.symm (0,z)) U)
 (reflection:∀s∈P,actualGraphFaceMetricPull (Q s)=Q s)
 (d k m:ℝ)(dp:0<d)(kn:0≤k)(kt:k<1)(mpos:0<m)(L:NNReal):
 let B:=fun s=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q s)
 ∃W:Opens E,actualAxisRepack.symm (0,z)∈W ∧ c30rTod6MeasuredClosedPhysicalChart Q H μ ν U W ∧ ∃b>0,b<d ∧ ∃r>0,r<b ∧ ∃price>0,
 ∀s∈P,∀v:V→ℝ,
 let D:=ball z b∩actualGraphFaceHalf
 let j:=actualGraphTiltedRepackImmersion v
 let p:=actualGraphVerticalPhysicalSlope v
 let n:=fun x=>stationaryGraphNormalCoord (B s) p (j x)
 ContDiffOn ℝ ∞ v D→
 (∀x∈D,‖fderiv ℝ v x‖≤(L:ℝ) ∧ m≤stationaryGraphPressure (B s) p (j x) ∧ |v x|≤k*x 0)→
 (∀x∈D,(∀w,chartB (B s) (j x) (n x) (fderiv ℝ j x w)=0) ∧ actualGraphImmersionMaximalGauge (B s) j n x=0)→
 ∃e:C30RTod6ActualFiniteComparisonHalfGraph B (P×ˢ(W:Set E)) z r price (max (L:ℝ) k) L,
   e.s=s ∧ EqOn e.b v D ∧ (∀q:V,q 0=0→e.b q=0):=by
 classical
 intro B
 obtain ⟨W,pW,withinU,joint,full⟩:=wedge
 let low:=min μ ν
 let high:=max μ ν
 have units:low≤high:=(min_le_left _ _).trans (le_max_left _ _)
 have hu:μ∈Icc low high:=⟨min_le_left _ _,le_max_left _ _⟩
 have hv:ν∈Icc low high:=⟨min_le_right _ _,le_max_right _ _⟩
 obtain ⟨δ,δp,a,ap,pr⟩:=c30rTod6_the_actual_positive_gravity_signed_chamber_itself_pays_a_common_native_pressure_floor_for_the_true_trapped_jet_at_every_nearby_seam_point_of_the_physical_parameter_family Q U z native reflection low high k (lt_min mp np) units kn kt
 obtain ⟨t,tp,events⟩:=chartContainsLinearTrap W z z0 pW k kn
 let b:=min (d/2) (min a t)
 have bp:0<b:=lt_min (half_pos dp) (lt_min ap tp)
 have bd:b<d:=(min_le_left _ _).trans_lt (half_lt_self dp)
 have ba:b≤a:=(min_le_right _ _).trans (min_le_left _ _)
 have bt:b≤t:=(min_le_right _ _).trans (min_le_right _ _)
 let r:=b/2
 have rp:0<r:=half_pos bp
 have rb:r<b:=half_lt_self bp
 have m₁:0<min m δ:=lt_min mpos δp
 refine ⟨W,pW,⟨withinU,joint,full⟩,b,bp,bd,r,rp,rb,min m δ,m₁,?_⟩
 intro s hs v D j p n vs measured geometry
 let u:V→ℝ:=fun x=>if 0<x 0 then v x else 0
 have gyi(t:ℝ)(tt:t∈P)(y:E)(yy:y∈W):=(full t tt).2 y yy
 have det(y:E)(hy:y∈W):(B s y).det<0:=(gyi s hs y hy).1
 have sym(y:E)(hy:y∈W):(B s y).transpose=B s y:=(gyi s hs y hy).2.2.2.1
 have gl(y:E)(hy:y∈W):∃A:E≃L[ℝ]E,∀a b,chartB (B s) y a b=graphMinkowskiPair (A a) (A b):=by
   obtain ⟨J,read⟩:=(gyi s hs y hy).2.2.2.2.1
   exact ⟨J,fun a b=>(sameTrueCoframe (B s) y (sym y hy) a b).trans (read a b)⟩
 obtain ⟨_,_,_,sect⟩:=c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock
 let T:=c30rTod6LiftAClosedPhysicalParameter s
 have ts:c30rTod6ClosedPhysicalClock T=s:=sect s hs
 let inc:E→ℝ×E:=fun y=>(T,y)
 have ic:ContDiff ℝ ∞ inc:=contDiff_const.prodMk contDiff_id
 have gs(i l:Ix4):ContDiffOn ℝ ∞ (fun y=>B s y i l) W:=by
   have ct:ContDiffOn ℝ ∞ ((fun q:ℝ×E=>B (c30rTod6ClosedPhysicalClock q.1) q.2 i l)∘inc) (W:Set E):=(joint i l).comp ic.contDiffOn (fun _ h=>h)
   simpa only [Function.comp_def,inc,ts] using ct
 have maps(y:V)(hy:y∈D):j y∈W:=by
   change actualAxisRepack.symm (v y,y)∈W
   have py : 0<y 0 := hy.2
   exact events y (ball_subset_ball bt hy.1) _ (by simpa only [abs_of_pos py] using (measured y hy).2.2)
 have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)
 let Pos:Opens V:=⟨D,isOpen_ball.inter po⟩
 have pos:∀x∈Pos,0<stationaryGraphPressure (B s) p (j x):=fun x hx=>mpos.trans_le (measured x hx).2.1
 have inside:MapsTo j Pos W:=fun x hx=>maps x hx
 have won:=tod6_native_positive_half_gauge_pays_its_own_tests_at_every_compact_support (B s) v Pos W gs det sym gl
   (vs.of_le (by simp)) inside pos (fun x hx=>(geometry x hx).1) (fun x hx=>(geometry x hx).2)
 have localEq(x:V)(hx:x∈D):u=ᶠ[𝓝 x]v:=by
   filter_upwards [po.mem_nhds hx.2] with y hy
   exact if_pos hy
 have eqD:EqOn u v D:=fun x hx=>(localEq x hx).self_of_nhds
 have zero(x:V)(hx:x 0=0):u x=0:=by simp [u,hx]
 have jet(x:V)(hx:x∈D):actualGraphFullJetDisplay u x=actualGraphFullJetDisplay v x:=by
   unfold actualGraphFullJetDisplay
   rw [eqD hx,(localEq x hx).fderiv_eq]
 have gr(x:V)(hx:x∈ball z b)(px:0<x 0):‖fderiv ℝ u x‖≤(L:ℝ) ∧ m≤actualGraphNativeFullJetPressure (B s) (actualGraphFullJetDisplay u x):=by
   have H:x∈D:=⟨hx,px⟩
   rw [(localEq x H).fderiv_eq,jet x H,tod6_same_strictly_positive_real_graph_has_one_pressure_in_both_native_displays]
   exact ⟨(measured x H).1,(measured x H).2.1⟩
 have tr(x:V)(hx:x∈ball z b)(px:0<x 0):|u x|≤k*x 0:=by
   rw [eqD (show x∈D from ⟨hx,px⟩)];exact (measured x ⟨hx,px⟩).2.2
 have half(φ:V→ℝ)(cf:ContDiff ℝ ∞ φ)(cp:HasCompactSupport φ)(su:tsupport φ⊆D):
    (∫x,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux (B s) i.succ (actualGraphFullJetDisplay u y))
      (actualGraphVerticalOriginalLowerSource (B s)∘actualGraphFullJetDisplay u) φ x)=0:=by
   exact (tod6_weak_tests_only_read_original_full_jets_on_their_true_compact_support (B s) u v φ
     (fun x hx=>jet x (su hx))).trans (won φ cf cp su)
 have tube(x:V)(hx:x∈ball z r)(h:ℝ)(hh:|h|≤k*|x 0|):(s,actualAxisRepack.symm (h,x))∈P×ˢ(W:Set E):=
   ⟨hs,events x (ball_subset_ball (rb.le.trans bt) hx) h hh⟩
 have xt(x:V)(hx:x∈ball z r)(eq:x 0=0):B s (actualAxisRepack.symm (0,x)) 0 0<0:=
   (gyi s hs _ (tube x hx 0 (by simp [eq])).2).2.1
 have price(x:V)(hx:x∈ball z r)(eq:x 0=0)(f:V→ℝ)(tt:∀ᶠ y in 𝓝 x,|f y|≤k*|y 0|):
   δ≤actualGraphNativeFullJetPressure (B s) (actualGraphFullJetDisplay f x):=
   (pr x (ball_subset_ball (rb.le.trans ba) hx) eq f tt s hs μ hu ν hv).le
 obtain ⟨_,e,es,eb⟩:=c30rTod6_the_true_finite_punctured_solution_accepts_the_pressure_of_its_trapped_original_normal_jets_directly_on_the_actual_angular_open_room
    B (P×ˢ(W:Set E)) s (fun q h=>(gyi q.1 h.1 q.2 h.2).1) u z z0 r b rp rb L k m δ kn mpos δp (full s hs).1 zero (vs.congr eqD) gr tr tube xt price half
 exact ⟨e,es,by rw [eb];exact eqD,by rw [eb];exact zero⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_lorentz_and_true_jet_rooms_of_the_same_physical_wedge_pay_the_actual_reflected_limit_its_entire_half_graph_directly_from_its_measured_positive_maximal_geometry
