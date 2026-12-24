import C30RTod5EveryPointOnTheSameTrueFixedAlphaRoofUsesTheOriginalCompactZeroAndItsOwnLiteralRegisteredNativeLapse
import C30RTod5TheFixedOriginalExtremeRoomControlsAllOfItsAdmittedSmallMaximalRoofsWithoutChoosingTheLateNativeFamilyR2
import C30RTod5TheGenuineExtremePowerHeightHasOneVanishingFixedAlphaScaleModulusOnItsWholeOriginalRatioWindow

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S D C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
    [TopologicalSpace D][T2Space D][ChartedSpace V D][IsManifold CutModel ∞ D]
    [TopologicalSpace C]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The implicit same whole-angle roof of the original retained compact
root is small after its own physical scale. The equation defining the roof
and the exact open stationary product clock already identify its entire
physical graph, so the registered native lapse and the elliptic comparison
law need no additional time-mixing graph or chosen observer. -/
theorem c30rTod5_the_unchanged_extreme_compact_root_and_its_own_scaled_whole_angle_height_give_the_true_local_comparison_roof_and_native_base_lapse
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph Q D)(s:ℝ)(ss:s∈Icc (0:ℝ) 1)
    (base:D)(u:D→ᵇℝ)(root:C30RTod5ActualNormalizedSharpZero F base s u)
    (inv:∀p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
      actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L v) (L w))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (a:OpenPartialHomeomorph C Ω)(e:OpenPartialHomeomorph Q (ℝ×C))
    (Φ:C×ℝ→C)(rot:StationaryFlow C)(σ ε B:ℝ)(sig:σ^2=1)(ep:0<ε)
    (X:E→M)(T:E→E)(O:Opens E)(U:Opens V)(h:ℝ×C→ℝ):
    letI:=H.actualOrbitChartedSpace
    let f:=c30rTod5CanonicalTravelSlots
    let depth:=fun x:V=> -Real.log (ε*x 0)
    let α:=fun x:V=>a.symm (x 1,x 2)
    let w:=fun x:V=>ε*h (depth x,α x)
    let time:=fun z:E=>σ*((f z).1/ε)
    let q:=fun z:E=>e.symm (-Real.log (ε*(f z).2.1),
      rot.eval (-((f z).1/ε)) (Φ (a.symm (f z).2.2,-((f z).2.1*(f z).1))))
    let Y:=fun z:E=>(N.product (time z,q z)).val
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
    let K:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
    let j:=actualGraphTiltedRepackImmersion w
    let W:=actualGraphVerticalPhysicalSlope w
    let n:=stationaryGraphNormalCoord K W∘j
    let b:=fun x:V=>P (q (j x))
    let price:=fun x:V=>actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (b x) (u∘(A.chart (b x)).symm)
    let L:=fun x:V=>c30rTod2OriginalStationaryComparisonL N Qe s (P.symm (b x))
    ((U:Set V)⊆{x:V|x 0∈Ioo (1/4:ℝ) 4})→
    ContDiffOn ℝ ∞ w U→
    (∀x∈U,let d:=depth x;let y:=α x;let f:=h (d,y)
      f=σ*u (P (e.symm (d,rot.eval (-f) (Φ (y,-(Real.exp (-d)*f)))))) ∧
      |f|≤B+17*(Real.exp (-d))^(-(1/2:ℝ)))→
    (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,a y))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
    (∀z∈O,q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧ ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧ X z=Y z)→
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)→
    (∀z∈O,IsUnit (G z).det ∧ (G z).transpose=G z)→
    (∀z∈O,mfderiv NativeSpaceTimeModel STModel X z (T z)=H.T (X z))→
    (∀z∈O,(∃L:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (L v) (L w))∧G z 0 0<0)→
    c30rTod5GenuineLocalMaximalExtremeRoof K w U O ∧
    (∀x∈U,|w x|≤c30rTod5OriginalExtremeScaleHeightModulus B ε) ∧
    (∀x∈U,j x∈O→0<price x ∧ |(L x)^(1/3:ℝ)/Real.sqrt (price x)|=
      (c30rGlobalL Qe s (Y (j x)))^(1/3:ℝ)*|chartB K (j x) (n x) (T (j x))|) ∧
    EqOn G K O ∧
    ∀x∈U,j x∈O→∀ᶠ y in 𝓝 x,time (j y)=u (P (q (j y))):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro f depth α w time q Y G K j W n b price L Ur ws hdata reg book gs gd kill lz
  have graph(x:V)(xu:x∈U)(xo:j x∈O):X (j x)=(N.product (u (P (q (j x))),q (j x))).val:=by
    let d:=depth x
    let α':=α x
    let k:=h (d,α')
    have slot:f (j x)=(w x,x 0,(x 1,x 2)):=rfl
    have s₀:(f (j x)).1=ε*k:=congrArg Prod.fst slot
    have s₁:(f (j x)).2.1=x 0:=congrArg (fun y:ℝ×ℝ×Ω=>y.2.1) slot
    have s₂:(f (j x)).2.2=(x 1,x 2):=congrArg (fun y:ℝ×ℝ×Ω=>y.2.2) slot
    have clk:(f (j x)).1/ε=k:=by rw [s₀,mul_comm ε k,mul_div_cancel_right₀ _ ep.ne']
    have ρp:0<ε*x 0:=mul_pos ep ((by norm_num : (0:ℝ)≤1/4).trans_lt (Ur xu).1)
    have expd:Real.exp (-d)=ε*x 0:=by dsimp only [d,depth];rw [neg_neg,Real.exp_log ρp]
    have angle:x 0*(ε*k)=Real.exp (-d)*k:=by rw [expd];ring
    have atq:q (j x)=e.symm (d,rot.eval (-k) (Φ (α',-(Real.exp (-d)*k)))):=by
      dsimp only [q]
      rw [clk,s₁,s₂,s₀,angle]
    have hk:k=σ*u (P (q (j x))):=(hdata x xu).1.trans (congrArg (fun z=>σ*u (P z)) atq.symm)
    have tt:time (j x)=u (P (q (j x))):=by
      dsimp only [time]
      rw [clk,hk,←mul_assoc,←pow_two,sig,one_mul]
    exact (book (j x) xo).2.2.2.trans (congrArg (fun t:ℝ=>(N.product (t,q (j x))).val) tt)
  have core:=c30rTod5_one_actual_normalized_extreme_zero_pays_every_point_of_its_induced_fixed_alpha_roof_and_exact_same_native_base_lapse
    N Qe A F P s ss base u root inv lor gap X time q (q∘j) T O U w ws reg book gs gd kill graph lz
  have same:EqOn G K O:=
    (c30rTod5_the_genuine_extreme_event_reread_keeps_the_same_four_metric_all_local_jets_and_the_physical_Killing_column
      (c30rGlobalSharpTensor Qe s) X Y O (fun z hz=>(book z hz).2.2.2) T).1
  refine ⟨⟨ws,fun x xu xo=>(core x xu xo).1⟩,?_,fun x xu xo=>(core x xu xo).2,same,?_⟩
  · intro x xu
    exact c30rTod5_the_same_extreme_power_height_gives_one_vanishing_scaled_modulus_on_every_actual_buffered_ratio
      B ε (x 0) (h (depth x,α x)) ep (Ur xu).1.le (hdata x xu).2
  · intro x xu xo
    have germ:=c30rTod5_the_same_true_fixed_alpha_graph_event_identifies_both_its_native_height_and_its_original_orbit_on_the_whole_physical_germ
      N P X time q (q∘j) u w U O x xu (ws.contDiffAt (U.isOpen.mem_nhds xu)) xo
      (fun z hz=>(book z hz).2.2.2) graph
    exact germ.mono (fun _ p=>p.1)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_unchanged_extreme_compact_root_and_its_own_scaled_whole_angle_height_give_the_true_local_comparison_roof_and_native_base_lapse
