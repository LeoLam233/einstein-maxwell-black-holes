import C30RSeatEndsTod6.C30RTod6TheSameUncutFinalSectionHasItsNativeMeanCurvatureInTheActualPhysicalSharpMetricBeforeEveryTimeMixingEndChart

/-! At a candidate time on a true material fibre, the physical
timelike derivative cannot lie in the spatial graph tangent plane of
the same uncut s=0 section. The original uncut height is differentiated
in its own original orbit chart; no final limit uses the time observer
of a different compact graph. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix Topology
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.Recovery
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

theorem c30rTod2_the_true_physical_stationary_sharp_tangent_of_the_same_uncut_section_cannot_be_the_timelike_material_fibre_derivative
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (w:C30RBase H→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (path:ℝ→C30RBase H)(t a:ℝ)(v:V):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let q:=path t
    let e:=extChartAt CutModel q
    let h:=c30rNativeHeight H w q
    let b:=c30rModelCenter H q
    let j:=c30rHeightPoint h
    let z:=j b
    let G:=c30rGSharpFromOriginal D Qe q 0
    ContMDiff CutModel RModel ∞ w →
    c30rZeroPhysicalGraphLaw D Qe q h →
    ContinuousAt path t →
    HasDerivAt (e∘path) v t →
    chartB G z (actualAxisRepack.symm (a,v)) (actualAxisRepack.symm (a,v))<0 →
    ∃d:ℝ,HasDerivAt (fun s=>w (path s)) d t ∧ d≠a:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro q e h b j z G ws law pc velocity timelike
  have qe:q∈e.source:=mem_extChartAt_source q
  have bt:b∈e.target:=e.map_source qe
  have ei:ContMDiffAt CutModel CutModel ∞ e.symm b :=
    (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds bt)
  have hh:DifferentiableAt ℝ h b:=
    (contMDiffAt_iff_contDiffAt.mp (ws.contMDiffAt.comp b ei)).differentiableAt (by simp)
  have eqb:(e∘path) t=b:=rfl
  have comp:HasDerivAt (h∘(e∘path)) (fderiv ℝ h b v) t :=
    hh.hasFDerivAt.comp_hasDerivAt_of_eq t velocity eqb.symm
  have same:(fun s=>w (path s))=ᶠ[𝓝 t] (h∘(e∘path)) := by
    filter_upwards [pc.tendsto.eventually ((isOpen_extChartAt_source q).mem_nhds qe)] with s sE
    change w (path s)=w (e.symm (e (path s)))
    rw [e.left_inv sE]
  refine ⟨fderiv ℝ h b v,comp.congr_of_eventuallyEq same,?_⟩
  intro no
  have read:fderiv ℝ j b v=actualAxisRepack.symm (a,v) := by
    change fderiv ℝ (actualGraphTiltedRepackImmersion h) b v=_
    rw [actualGraph_same_tilted_repack_immersion_true_differential h b v hh,no]
  let m:=stationaryGraphNormalCoord G (c30rHeightSlope h) z
  have native :=
    c30rTod6_the_same_uncut_horizontal_section_has_ordinary_zero_geometric_trace_in_the_actual_stationary_sharp_metric_before_any_rank_or_material_change
      D Qe w q gap ws law
  have unit:chartB G z m m= -1:=native.2.2.2.1
  have orth:chartB G z m (fderiv ℝ j b v)=0:=native.2.2.2.2.2.1 v
  have vis:c30rInsideSource H q z:=by
    change (actualAxisRepack (j b)).2∈e.target
    rw [c30rHeightPoint_spatial]
    exact bt
  let X:=c30rSourceRoom D q
  have vo:X z∈H.outside:=(D.product ((actualAxisRepack z).1,e.symm (actualAxisRepack z).2)).property
  obtain ⟨L,lu⟩:=c30rGlobalSharpNativeLorentzFrame Qe 0 ⟨le_rfl,zero_le_one⟩ (X z) (gap _ vo)
  let DX:=mfderiv STModel STModel X z
  have wr (u w:E):chartB G z u w=graphMinkowskiPair (L (DX u)) (L (DX w)) :=
    (c30rTrueSharpChartAllTangentRead D Qe q 0 z vis u w).trans (lu _ _)
  let c:=fderiv ℝ j b v
  have neg:graphMinkowskiPair (L (DX c)) (L (DX c))<0:=by
    rw [←wr]
    change chartB G z (fderiv ℝ j b v) (fderiv ℝ j b v)<0
    rwa [read]
  have nz:L (DX c)≠0:=by
    intro hz
    rw [hz] at neg
    simp [graphMinkowskiPair] at neg
  exact (not_lt_of_gt
    (actualGraph_minkowski_orthogonal_to_unit_timelike_positive (L (DX m)) (L (DX c))
      ((wr m m).symm.trans unit) ((wr m c).symm.trans orth) nz)) neg

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_true_physical_stationary_sharp_tangent_of_the_same_uncut_section_cannot_be_the_timelike_material_fibre_derivative
