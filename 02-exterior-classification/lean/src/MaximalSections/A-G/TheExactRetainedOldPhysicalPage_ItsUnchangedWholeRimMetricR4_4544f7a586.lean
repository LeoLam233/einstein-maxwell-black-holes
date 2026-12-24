import C30RTod5EveryLiteralOriginalCompactTubeEntersBothActualNativeFillingCopiesInAllItsOwnChartsR3
import C30RSeatHorizontalGlobalTensor
import C30RTod5TheSameActuallySolvedOldGraphObtainsItsCompactHeightBoundFromOnlyTheOriginalPhysicalCausalWindowR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S I J:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [Fintype I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local notation "Ω" => (ℝ×ℝ)

set_option maxHeartbeats 0 in
/-- The original open tube containing the fixed comparison rim reads
the pre-existing physical solver and its pre-existing maximal height.
This is exact on the original retained page and all real chart times,
with no newly chosen native atlas or graph. -/
theorem c30rTod5_the_original_unchanged_open_rim_buffer_supplies_the_exact_retained_page_and_all_the_native_solver_rim_inputs
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)(φ:I→ℝ→ℝ)
    (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L I){S₁:Set ℝ}
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
    (sides:∀i,R.side i=Subtype.val ⁻¹' (e i).source)
    (old:Bool×Q)(terminal:J)(base:c30rTod5SameOriginalCut e c)
    (B O:Set Q)(Oo:IsOpen O)(BO:B⊆O)(OK:O⊆c30rTod5SameOriginalCut e c)
    (retained:∀q (h:q∈O),(⟨q,OK h⟩:c30rTod5SameOriginalCut e c)∉R.baseClosed):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    (∀q:K,q∉R.baseClosed→∀j p,q.val∈(extChartAt CutModel p).source→
      let x:=actualFillingDoubleIncl d j q
      let i:C30RTod5SignedFillIndex H J:=.inl (j,p)
      x∈(C.chart i).source ∧ C.chart i x=(extChartAt CutModel p) q.val ∧
      ∀s:ℝ,Z.actualTensor 1 i (C.chart i x)=
        c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (s,(extChartAt CutModel p) q.val)))→
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')
      (j:D→C30RTod5SignedFillIndex H J)(u:BoundedContinuousFunction D ℝ)(H₀:ℝ),
    (∀x,A'.chart x=C.chart (j x))→
    (∀p:K,0<d p→j (actualFillingDoubleIncl d true p)=.inl (true,p.val))→
    (∀x y,F.G 1 x y=Z.actualTensor 1 (j x) y)→
    (∀q∈B,|c30rTod5PositiveFillingHeightOnOriginalBase K d u q|≤H₀)→
    ∃P:OpenPartialHomeomorph Q D,P.source=O ∧
      (∀q (hq:q∈O),P q=actualFillingDoubleIncl d true ⟨q,OK hq⟩) ∧
      ContMDiffOn CutModel CutModel ∞ P.symm P.target ∧
      (∀q∈B,|u (P q)|≤H₀) ∧
      ∀p q,p∈B→q∈B→q∈(extChartAt CutModel p).source→
        let E:=extChartAt CutModel p
        P q∈(A'.chart (P p)).source ∧ A'.chart (P p) (P q)=E q ∧
        ∀t:ℝ,(F.nativeSharp 1).metricAt 0 (P p) (actualAxisRepack.symm (t,E q))=
          c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (t,E q)):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro K d D C Z raw A' F j u H₀ chart labels G height
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  have positive(q:Q)(hq:q∈O):0<X.radius q:=by
    refine lt_of_le_of_ne (X.rangeRadius q).1 (Ne.symm ?_)
    intro h
    obtain ⟨i,qi,he⟩:=(X.zeroSection q (OK hq)).mp h
    have hq' : (⟨q,OK hq⟩:K)∈R.side i:=by rw [sides];exact qi
    apply retained q hq
    unfold C30RTod5ActualSameTruncationShellRoster.baseClosed
    have comparison:d (⟨q,OK hq⟩:K)≤R.hi i:=by
      change X.radius q≤R.hi i
      rw [h]
      exact ((R.loPositive i).trans (R.loLtHi i)).le
    exact mem_iUnion.mpr ⟨i,hq',comparison⟩
  obtain ⟨P,src,read,_,_,Ps,exactP⟩:=
    c30rTod5_the_literal_unchanged_original_tube_is_smooth_in_both_signed_native_filling_copies
      K O Oo OK base X.radius X.continuousRadius positive A L W.nativeEnter W.native true
  refine ⟨P,src,read,Ps,?_,?_⟩
  · intro q hq
    rw [read q (BO hq)]
    have Kq:q∈K:=OK (BO hq)
    have w:=height q hq
    unfold c30rTod5PositiveFillingHeightOnOriginalBase at w
    rw [dif_pos Kq] at w
    exact w
  intro p q bp bq qE E
  let i:C30RTod5SignedFillIndex H J:=.inl (true,p)
  have jp:j (P p)=i:=by
    rw [read p (BO bp)]
    exact labels ⟨p,OK (BO bp)⟩ (positive p (BO bp))
  have cq:P q∈(C.chart i).source ∧ C.chart i (P q)=E q ∧
      ∀t:ℝ,Z.actualTensor 1 i (C.chart i (P q))=
        c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (t,E q)):=by
    rw [read q (BO bq)]
    exact raw ⟨q,OK (BO bq)⟩ (retained q (BO bq)) true p qE
  have hchart:A'.chart (P p)=C.chart i:=(chart (P p)).trans (congrArg C.chart jp)
  refine ⟨hchart.symm ▸ cq.1,by rw [hchart];exact cq.2.1,?_⟩
  intro t
  let z:=actualAxisRepack.symm (t,E q)
  have Ez:(actualAxisRepack z).2=E q:=by simp only [z,ContinuousLinearEquiv.apply_symm_apply]
  have hz:(F.nativeSharp 1).metricAt 0 (P p) z=
      (F.nativeSharp 1).metricAt 0 (P p) (actualFillingNativeADMRead (P p) (E q)):=by
    unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
    rw [Ez,ContinuousLinearEquiv.apply_symm_apply]
  change (F.nativeSharp 1).metricAt 0 (P p) z=c30rGSharpFromOriginal N Qe p 1 z
  rw [hz,F.nativeSharpReadsAllOriginalMetricSlots,G,jp]
  exact (congrArg (Z.actualTensor 1 i) cq.2.1.symm).trans (cq.2.2 t)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_unchanged_open_rim_buffer_supplies_the_exact_retained_page_and_all_the_native_solver_rim_inputs
