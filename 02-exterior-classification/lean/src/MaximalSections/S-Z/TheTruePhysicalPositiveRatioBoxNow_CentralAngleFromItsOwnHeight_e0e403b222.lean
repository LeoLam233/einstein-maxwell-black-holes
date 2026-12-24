import C30RTod5OneActualMovingEndWriterOfTheSameUncutOldSectionInheritsItsOwnMaximalEquationAndFutureNormalInAnyPositiveMetricUnitsR2
import C30RTod5TheSameOriginalFiniteCorotatingSectionSuppliesItsBoundedSmoothRoofAndExactOldOrbitOnEveryTrueZoomR3
import C30RTod6TheGenuineCanonicalMaximalGraphThroughoutTheFullPositiveGravityAngularRoomPaysItsPhysicalTimeVectorAndClockAndUsesOnlyItsActualFutureNormal

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "PC" => (RModel.prod I₂)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- This uses the original one uncut old graph and its actual positive
end metric inside the genuine comparison box. It needs only the real
material reads of that box, not a maximal equation for a second graph,
a separately supplied normal, or a boundary angle. -/
theorem c30rTod5_the_one_actual_bounded_corotating_old_section_pays_its_central_angle_inside_its_true_normal_and_angular_comparison_box
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(a:OpenPartialHomeomorph C Ω)(u:Q→ℝ)
    (P:ℝ→C→C)(h:ℝ×C→ℝ)(l B ε σ:ℝ)(y:Ω)(ep:0<ε)(ss:σ^2=1)
    (R A M₀:ℝ)(Rp:0<R)(Ap:0<A)
    (X:E→H.actualOutsideOpen)(G:Cov2)(W:Set E)(Wo:IsOpen W):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let O:Set (ℝ×C):=Ioi l×ˢuniv
    let inv:=fun z:ℝ×C=>(z.1,P (-h z) z.2)
    let K:={x:V| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
    let V₀:={x:V|0<x 0 ∧ l< -Real.log (c30rTod5FiniteZoomSpaceRadius ε x) ∧
      c30rTod5FiniteZoomSpaceAngle y ε x∈a.target}
    let v:=fun x:V=>σ*h (-Real.log (c30rTod5FiniteZoomSpaceRadius ε x),a.symm (c30rTod5FiniteZoomSpaceAngle y ε x))
    let j:=actualGraphTiltedRepackImmersion v
    let p:=actualGraphVerticalPhysicalSlope v
    let n:=fun x=>stationaryGraphNormalCoord G p (j x)
    ContMDiff CutModel RModel ∞ u →
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q)) →
    ContMDiffOn I₂ I₂ ∞ a.symm a.target →
    ContMDiffOn PC RModel ∞ h O → (∀z∈O,|h z|≤B) →
    EqOn (u∘e.symm∘inv) h O →
    K⊆V₀ → c30rTod5ClosedRectangularPhysicalComparisonBox B R A⊆W →
    ContMDiffOn NativeSpaceTimeModel STModel ∞ X W →
    (∀z∈W,X z=N.product (σ*axisRead 0 z,e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius ε z),
      P (-(σ*axisRead 0 z)) (a.symm (c30rTod5FiniteZoomMaterialAngle y ε z))))) →
    EqOn G (fun z=>ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull (fun w=>(X w).val) H.g z) W →
    (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W) →
    (∀z∈W,(G z).det≠0) → (∀z∈W,(G z).transpose=G z) →
    (∀z∈W,∃ I:E≃L[ℝ]E,∀b c,chartB G z b c=graphMinkowskiPair (I b) (I c)) →
    (∀z∈W,G z 0 0<0) →
    c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A M₀ →
    (∀x∈K,0<stationaryGraphPressure G p (j x) ∧
      ∃q:Q,X (j x)=N.product (u q,q)) ∧
    ∀x:V,x 0=1→x 1=0→x 2=0→
      -chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M₀:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro O inv K V₀ v j p n us law as hs height read sub full xs event raw gs gd gy fr time compare
  obtain ⟨vo,vs,vb,root⟩:=c30rTod5_the_same_positive_corotating_native_section_supplies_the_true_smooth_bounded_height_for_every_actual_finite_zoom
    e a u P h l B ε σ y ep ss as hs height read
  let U:=V₀∩j ⁻¹' W
  have jc:ContinuousOn j V₀:=actualAxisRepack.symm.continuous.comp_continuousOn (vs.continuousOn.prodMk continuousOn_id)
  have Uo:IsOpen U:=jc.isOpen_inter_preimage vo Wo
  obtain ⟨_,_,_,_,_,_,coord,_⟩:=
    c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A Rp Ap
  have into:K⊆U:=fun x hx=>⟨sub hx,full (show j x∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A from
    ⟨abs_le.mp (vb x (sub hx)),(coord x).mp hx⟩)⟩
  have same(x:V)(XU:x∈U):∃q:Q,X (j x)=N.product (u q,q):=by
    let q:=e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius ε (j x)),
      P (-(σ*axisRead 0 (j x))) (a.symm (c30rTod5FiniteZoomMaterialAngle y ε (j x))))
    exact ⟨q,(event _ XU.2).trans (congrArg (fun w:ℝ=>N.product (w,q)) (root x XU.1))⟩
  have lor(z:E)(Z:z∈W)(b:E)(bn:chartB G z b b<0)(c:E)(oc:chartB G z b c=0)(ne:c≠0):
      0<chartB G z c c:=by
    obtain ⟨I,eq⟩:=fr z Z
    by_contra! no
    have sym:chartB G z c b=chartB G z b c:=
      c30rLead14_written_symm_of_same_matrix G z c b
        (fun i k=>(congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i k) (gy z Z)).symm)
    have nz:I c≠0:=fun f=>ne (I.injective (f.trans I.map_zero.symm))
    have result:=c30rLead14_minkowski_causal_perp_written (I c) (I b) nz (eq c c ▸ no)
      (eq c b ▸ sym.trans oc)
    rw [←eq b b] at result
    exact bn.not_ge result
  obtain ⟨ns,geo⟩:=
    c30rTod5_the_true_original_event_of_the_same_uncut_old_maximal_section_pays_its_own_smooth_normal_and_zero_gauge_in_any_actual_moving_writer
      N Qe u X G v ε⁻¹ (inv_pos.mpr ep) U W Uo Wo
      us law xs (vs.mono inter_subset_left) (fun _ z=>z.2) same raw gs gd gy
      (fun x hx=>lor (j x) hx.2) (fun x hx=>by rw [chartB_eval];simpa [eAxis] using time (j x) hx.2)
  have bound:=compare U v n Uo into (vs.mono inter_subset_left) ns (fun x hx=>vb x (sub hx))
    (fun x hx=>⟨(geo x hx).2.1,(geo x hx).2.2.1,(geo x hx).2.2.2.1,(geo x hx).2.2.2.2.2⟩)
  exact ⟨fun x hx=>⟨(geo x (into hx)).1,same x (into hx)⟩,bound⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_one_actual_bounded_corotating_old_section_pays_its_central_angle_inside_its_true_normal_and_angular_comparison_box
