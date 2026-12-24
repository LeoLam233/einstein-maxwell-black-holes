import C30RTod6AllRealNondegenerateEndSpheresOfTheRecedingFillingsHaveOneComparisonRadiusAndOneThresholdFromTheirActualMeasuredHalfGraphsWithoutASuppliedHolderPrice
import C30RTod6TheGenuineInverseMeridianOfOnePuncturedComparisonLimitProducesItsSmoothSpatialRegraphAndExactTimeMixingImmersionOnEveryTruePositiveRadius

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

def c30rTod6ActualRegularAngularSlots:V→L[ℝ]P:=
 (EuclideanSpace.proj (0:Ix3)).prod ((EuclideanSpace.proj (1:Ix3)).prod (EuclideanSpace.proj (2:Ix3)))

def c30rTod6ActualRegularAngularPoint(p:P):V:=
 p.1•endUnitAxis 0+p.2.1•endUnitAxis 1+p.2.2•endUnitAxis 2

private theorem tod6_the_three_actual_regular_angular_slots_recover_the_same_point(p:P):
 c30rTod6ActualRegularAngularSlots (c30rTod6ActualRegularAngularPoint p)=p:=by
 change ((c30rTod6ActualRegularAngularPoint p) 0, (c30rTod6ActualRegularAngularPoint p) 1, (c30rTod6ActualRegularAngularPoint p) 2)=p
 ext <;> simp [c30rTod6ActualRegularAngularPoint,endUnitAxis]

private theorem tod6_regular_graph_slope_after_the_true_linear_angular_reader (w:P→ℝ)(p:P)(i:Ix3)
 (dw:DifferentiableAt ℝ w p):
 let C:=c30rTod6ActualRegularAngularSlots
 let x:=c30rTod6ActualRegularAngularPoint p
 let v:=w∘C
 let z:=actualAxisRepack.symm (w p,x)
 actualGraphVerticalPhysicalSlope v z i=fderiv ℝ w p (C (endUnitAxis i)):=by
 intro C x v z
 have inv:C x=p:=tod6_the_three_actual_regular_angular_slots_recover_the_same_point p
 have ds:DifferentiableAt ℝ w (C x):=by rw [inv];exact dw
 have dv:fderiv ℝ v x=(fderiv ℝ w (C x)).comp C:=(ds.hasFDerivAt.comp x C.hasFDerivAt).fderiv
 change (actualGraphFullJetDisplay v (actualAxisRepack (actualAxisRepack.symm (w p,x))).2).2.2 i=_
 rw [ContinuousLinearEquiv.apply_symm_apply,actualGraph_same_regraph_actual_slope_in_Appendix_axis,dv,inv];rfl

/-- The received physical points and their three gradients are those of
the same positive-radius limit already selected. Match to its actual
signed window by equality on the positive germ alone. The unit normal
and the limit pressure are reconstructed from the same metric and height;
neither is part of the registration. -/
theorem c30rTod6_the_actual_receding_regular_events_and_their_same_signed_limit_give_the_physical_finite_rim_extraction_read_by_the_entire_comparison_without_an_extra_normal_or_limit_pressure
 (Q:ActualNormalizedErnstPotentials H)(A:C30RTod6OneMeasuredSignedRimBox)(e:A.RealHalf)
 (X:E→M)(μ ν:ℝ)(μp:0<μ)(νp:0<ν)(κ:ℝ)(g:ℝ→Cov2)(O:TopologicalSpace.Opens E)(velocity:E→Ω)
 (s:ℕ→ℝ)(sc:Tendsto s atTop (𝓝 e.s))(hs:e.s∈Icc (0:ℝ) 1)(sn:∀ᶠ j in atTop,s j∈Icc (0:ℝ) 1)
 (R:ℕ→P)(r:P)(w:ℕ→P→ℝ)(w₀:P→ℝ)(ρ Rcut tile:ℝ)(time:ℝ→ℝ)
 (points:Tendsto R atTop (𝓝 r))(height:Tendsto (fun j=>w j (R j)) atTop (𝓝 (w₀ r)))
 (first:∀a:P,Tendsto (fun j=>fderiv ℝ (w j) (R j) a) atTop (𝓝 (fderiv ℝ w₀ r a)))
 (smooth:∀ᶠ j in atTop,DifferentiableAt ℝ (w j) (R j))(d₀:DifferentiableAt ℝ w₀ r)
 (physS:∀u∈Icc (0:ℝ) 1,∀v∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>g p.1 p.2 i j) (u,v))
 (phys:∀u∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→g u v=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q u) v)
 (good:∀u∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→0<c30rGlobalL Q u (X v)):
 let C:=c30rTod6ActualRegularAngularSlots
 let Y:=c30rTod6ActualRegularAngularPoint
 let x:=Y r
 let z:=actualAxisRepack.symm (w₀ r,x)
 let Z:=fun j=>actualAxisRepack.symm (w j (R j),Y (R j))
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let B:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν e.s
 (∀p,F p∈O→0<F p 0→0<F p 1→mfderiv STModel STModel X (F p) (F (c30rTod6TrueRegularBoostField κ (velocity p) p))=H.T (X (F p)))→
 F z∈O→0<F z 0→0<F z 1→ContinuousAt X (F z)→X (F z)∈H.outside→ContinuousAt velocity z→
 A.G e.s z=B z→EqOn e.b (w₀∘C) (ball A.z A.d∩actualGraphFaceHalf)→
 e.s∈closedBall A.c tile→x∈ball A.z Rcut→c30rTod6TheFootInTheActualFiniteGraphRoom x∈ball A.z Rcut→
 Rcut≤A.d/2→0<x 0→x 0≤1→x 0=actualGraphFaceRadialCoordinate κ time ρ→|time ρ|≤A.boost→
 (c30rGlobalL Q e.s (X (F z)))^(1/3:ℝ)≤A.factor→|κ|≤A.gravity→
 ‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (velocity z)‖≤A.spin→
 ∃a:C30RTod6ActualFiniteRimJetExtraction Q,A.Reads a tile Rcut ρ ∧ a.s₀=e.s ∧ a.z₀=z ∧
   (∀j,a.sample j=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν (s j) (Z j) (actualGraphVerticalPhysicalSlope (w j∘C))) ∧
   a.last=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν e.s z (actualGraphVerticalPhysicalSlope (actualGraphOddExtension e.b)):=by
 intro C Y x z Z F B motion zO zA zB xr ex vr matchG bEqual tileS here foot width xp xsmall cut tBound factor gravity spin
 have inv:C x=r:=tod6_the_three_actual_regular_angular_slots_recover_the_same_point r
 have yc:Continuous Y:=((continuous_fst.smul continuous_const).add ((continuous_fst.comp continuous_snd).smul continuous_const)).add ((continuous_snd.comp continuous_snd).smul continuous_const)
 have zc:Tendsto Z atTop (𝓝 z):=actualAxisRepack.symm.continuous.continuousAt.tendsto.comp (height.prodMk_nhds (yc.continuousAt.tendsto.comp points))
 have cap:x∈closedBall A.z (A.d/2):=mem_closedBall.mpr ((mem_ball.mp here).le.trans width)
 have domain:x∈ball A.z A.d∩actualGraphFaceHalf:=⟨ball_subset_ball (width.trans (half_le_self A.radpos.le)) here,xp⟩
 have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)
 have germ:actualGraphOddExtension e.b=ᶠ[𝓝 x](w₀∘C):=by
   filter_upwards [(isOpen_ball.inter po).mem_nhds domain] with y hy
   have py:0<y 0:=hy.2
   simpa only [actualGraphOddExtension,if_pos py.le] using bEqual hy
 let last:=actualGraphOddExtension e.b
 let P₀:=actualGraphVerticalPhysicalSlope last
 let PN:=fun j=>actualGraphVerticalPhysicalSlope (w j∘C)
 have same:last x=w₀ r:=germ.self_of_nhds.trans (congrArg w₀ inv)
 have eventEq:actualStationaryGraphWrittenInclusion last x=z:=by change actualAxisRepack.symm (last x,x)=_;rw [same]
 have lastSlope(i:Ix3):P₀ z i=fderiv ℝ w₀ r (C (endUnitAxis i)):=by
   change (actualGraphFullJetDisplay last (actualAxisRepack (actualAxisRepack.symm (w₀ r,x))).2).2.2 i=_
   rw [ContinuousLinearEquiv.apply_symm_apply,actualGraph_same_regraph_actual_slope_in_Appendix_axis]
   rw [show fderiv ℝ last x=fderiv ℝ (w₀∘C) x from germ.fderiv_eq]
   have ss:DifferentiableAt ℝ w₀ (C x):=by rw [inv];exact d₀
   change fderiv ℝ (w₀∘⇑C) x (endUnitAxis i)=_
   rw [(ss.hasFDerivAt.comp x C.hasFDerivAt).fderiv,inv];rfl
 have jet(i:Ix3):Tendsto (fun j=>PN j (Z j) i) atTop (𝓝 (P₀ z i)):=by
   rw [lastSlope i]
   apply (first (C (endUnitAxis i))).congr'
   filter_upwards [smooth] with j hj
   exact (tod6_regular_graph_slope_after_the_true_linear_angular_reader (w j) (R j) i hj).symm
 let J:=actualGraphFullJetDisplay last x
 have atp:actualGraphNativeFullJetEvent J=z:=eventEq
 have rs(i:Ix3):P₀ z i=J.2.2 i:=by
   change (actualGraphFullJetDisplay last (actualAxisRepack (actualAxisRepack.symm (w₀ r,x))).2).2.2 i=_
   rw [ContinuousLinearEquiv.apply_symm_apply]
 have press:actualGraphNativeFullJetPressure (A.G e.s) J=stationaryGraphPressure B P₀ z:=by
   unfold actualGraphNativeFullJetPressure;rw [atp];unfold stationaryGraphPressure;simp only [rs,matchG]
 have lower:0<stationaryGraphPressure B P₀ z:=by rw [←press];exact A.pressure.trans_le (e.price x cap).2
 let a:C30RTod6ActualFiniteRimJetExtraction Q:={
  X:=X,μ:=μ,ν:=ν,k:=κ,g:=g,O:=O,velocity:=velocity,s:=s,s₀:=e.s,z:=Z,z₀:=z,«P»:=PN,P₀:=P₀,
  sc:=sc,zc:=zc,vc:=vr,jet:=jet,os:=O.isOpen,hs:=hs,sn:=sn,smooth:=physS,phys:=phys,center:=zO,
  armA:=zA,armB:=zB,xreg:=xr,exterior:=ex,motion:=motion,good:=good,pressure:=lower }
 have rd:C30RTod6ComparisonObserverOnItsActualPositiveHalf e a ρ Rcut A.boost A.factor A.gravity A.spin:=
   {p:=x,t:=time,μpos:=μp,νpos:=νp,parameter:=rfl,event:=eventEq,slopes:=rfl,metric:=matchG,
    here:=here,foot:=foot,cut:=cut,small:=xsmall,timeBound:=tBound,factor:=factor,gravity:=gravity,rotation:=spin}
 exact ⟨a,⟨e,tileS,⟨rd⟩⟩,rfl,rfl,fun _=>rfl,rfl⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_receding_regular_events_and_their_same_signed_limit_give_the_physical_finite_rim_extraction_read_by_the_entire_comparison_without_an_extra_normal_or_limit_pressure
