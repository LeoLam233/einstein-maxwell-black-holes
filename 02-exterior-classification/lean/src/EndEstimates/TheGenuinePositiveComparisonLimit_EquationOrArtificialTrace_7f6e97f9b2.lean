import C30RTod6TheActualPuncturedLimitOnBothPositiveGravityNullRulersProducesItsOwnFullSignedPressureAndLipschitzRoomAtAnyAngularFootWithoutASeamDerivative
import C30RTod6TheMeasuredGeometricMaximalGaugeOfEveryActualPositiveFiniteFillingPaysAllTestsOnItsOwnUnmodifiedAnnulusWithTheExactTimeSource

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

/-- The height is only produced on the physical positive half. The trace
and signed weak equation are obtained here, by keeping that same height
on the positive germ, taking its forced zero trace, and using the actual
geometric equation there, with its genuine nonstationary lower term. -/
theorem c30rTod6_the_actual_punctured_regular_comparison_limit_produces_its_own_measured_signed_datum_and_full_weak_law_from_its_actual_geometry_on_the_positive_half
 (G:ℝ→Cov2)(U:Set (ℝ×E))(openU:IsOpen U)(s:ℝ)
 (smoothG:∀i k,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i k) U)
 (det:∀q∈U,(G q.1 q.2).det<0)(sym:∀q∈U,(G q.1 q.2).transpose=G q.1 q.2)
 (lor:∀q∈U,∃A:E≃L[ℝ]E,∀a b,chartB (G q.1) q.2 a b=graphMinkowskiPair (A a) (A b))
 (v:V→ℝ)(z:V)(z0:z 0=0)(r d:ℝ)(rp:0<r)(rd:r<d)(L:NNReal)(k m S:ℝ)(kn:0≤k)(kt:k<1)(mp:0<m)(Sp:0<S)
 (refl:actualGraphFaceMetricPull (G s)=G s)
 (tube:∀x∈ball z r,∀h:ℝ,|h|≤k*|x 0|→(s,actualAxisRepack.symm (h,x))∈U)
 (axis:∀x∈ball z r,x 0=0→∃(ell:ℝ)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ),
  0<ell ∧ ell≤S ∧ (∀u w,γ u w=γ w u) ∧ (∀u,u≠0→0<γ u u) ∧
  G s (actualAxisRepack.symm (0,x))=actualUnequalRindlerStaticFourGram ell 1 1 1 1 γ):
 let D:=ball z d∩actualGraphFaceHalf
 let j:=actualGraphTiltedRepackImmersion v
 let p:=actualGraphVerticalPhysicalSlope v
 let n:=fun x=>stationaryGraphNormalCoord (G s) p (j x)
 ContDiffOn ℝ ∞ v D→(∀x∈D,(s,j x)∈U)→
 (∀x∈D,‖fderiv ℝ v x‖≤(L:ℝ) ∧ m≤stationaryGraphPressure (G s) p (j x) ∧ |v x|≤k*x 0)→
 (∀x∈D,(∀u,chartB (G s) (j x) (n x) (fderiv ℝ j x u)=0) ∧ actualGraphImmersionMaximalGauge (G s) j n x=0)→
 let m₁:=min m ((1-k^2)/S)
 0<m₁ ∧ ∃e:C30RTod6ActualFiniteComparisonHalfGraph G U z r m₁ (max (L:ℝ) k) L,
   e.s=s ∧ EqOn e.b v D ∧ (∀x:V,x 0=0→e.b x=0):=by
 intro D j p n vs maps measured geometry m₁
 let b:V→ℝ:=fun x=>if 0<x 0 then v x else 0
 let inc:E→ℝ×E:=fun w=>(s,w)
 have ic:ContDiff ℝ ∞ inc:=contDiff_const.prodMk contDiff_id
 let W:Opens E:=⟨inc⁻¹' U, openU.preimage ic.continuous⟩
 have gs(i l:Ix4):ContDiffOn ℝ ∞ (fun y=>G s y i l) W:=(smoothG i l).comp ic.contDiffOn (fun _ h=>h)
 have gd(y:E)(hy:y∈W):(G s y).det<0:=det (s,y) hy
 have gy(y:E)(hy:y∈W):(G s y).transpose=G s y:=sym (s,y) hy
 have gl(y:E)(hy:y∈W):∃A:E≃L[ℝ]E,∀a b,chartB (G s) y a b=graphMinkowskiPair (A a) (A b):=lor (s,y) hy
 have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)
 let O:Opens V:=⟨D,isOpen_ball.inter po⟩
 have pos:∀x∈O,0<stationaryGraphPressure (G s) p (j x):=fun x hx=>mp.trans_le (measured x hx).2.1
 have inside:MapsTo j O W:=fun x hx=>maps x hx
 have won:=tod6_native_positive_half_gauge_pays_its_own_tests_at_every_compact_support (G s) v O W gs gd gy gl
   (vs.of_le (by simp)) inside pos (fun x hx=>(geometry x hx).1) (fun x hx=>(geometry x hx).2)
 have localEq(x:V)(hx:x∈D):b=ᶠ[𝓝 x]v:=by
   filter_upwards [po.mem_nhds hx.2] with y hy
   exact if_pos hy
 have eqD:EqOn b v D:=fun x hx=>(localEq x hx).self_of_nhds
 have zero(x:V)(hx:x 0=0):b x=0:=by simp [b,hx]
 have jet(x:V)(hx:x∈D):actualGraphFullJetDisplay b x=actualGraphFullJetDisplay v x:=by
   unfold actualGraphFullJetDisplay
   rw [eqD hx,(localEq x hx).fderiv_eq]
 have gr(x:V)(hx:x∈ball z d)(px:0<x 0):‖fderiv ℝ b x‖≤(L:ℝ) ∧ m≤actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay b x):=by
   have H:x∈D:=⟨hx,px⟩
   rw [(localEq x H).fderiv_eq,jet x H,tod6_same_strictly_positive_real_graph_has_one_pressure_in_both_native_displays]
   exact ⟨(measured x H).1,(measured x H).2.1⟩
 have tr(x:V)(hx:x∈ball z d)(px:0<x 0):|b x|≤k*x 0:=by
   rw [eqD (show x∈D from ⟨hx,px⟩)];exact (measured x ⟨hx,px⟩).2.2
 have half(φ:V→ℝ)(cf:ContDiff ℝ ∞ φ)(cp:HasCompactSupport φ)(su:tsupport φ⊆D):
    (∫x,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux (G s) i.succ (actualGraphFullJetDisplay b y))
      (actualGraphVerticalOriginalLowerSource (G s)∘actualGraphFullJetDisplay b) φ x)=0:=by
   exact (tod6_weak_tests_only_read_original_full_jets_on_their_true_compact_support (G s) b v φ
     (fun x hx=>jet x (su hx))).trans (won φ cf cp su)
 obtain ⟨positive,e,es,eb⟩:=c30rTod6_any_actual_finite_punctured_limit_pays_the_common_signed_measured_input_from_its_own_open_half_and_the_two_original_axis_slots_at_every_angle
   G U s det b z z0 r d rp rd L k m S kn kt mp Sp refl zero (vs.congr eqD) gr tr tube axis half
 exact ⟨positive,e,es,by rw [eb];exact eqD,by rw [eb];exact zero⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_punctured_regular_comparison_limit_produces_its_own_measured_signed_datum_and_full_weak_law_from_its_actual_geometry_on_the_positive_half
