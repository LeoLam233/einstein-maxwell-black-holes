import C30RTod5TheTruePhysicalPositiveRatioBoxNowMeasuresTheSameActualOldUncutGraphsCentralAngleFromItsOwnHeight
import C30RTod5TheTruePositiveNormalZoomIntoTheActualExteriorUsesItsOwnSmoothSubtypeWriterAndExactOriginalMetric
import C30RTod5TheSameTrueOrdinaryOrMixedFiniteZoomReadsTheExactOriginalCorotatingProductAtEachActualWrittenPoint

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

/-- The original open comparison chamber now receives the actual old
section. Its physical end flight is read throughout the same angular
room, and its comparison graph solves the real equation by original
section covariance, not by requiring another maximal-surface problem. -/
theorem c30rTod5_the_same_actual_general_finite_comparison_room_measures_the_real_old_section_without_any_local_normal_or_maximality_hypothesis
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(a:OpenPartialHomeomorph C Ω)(u:Q→ℝ)
    (P:ℝ→C→C)(h:ℝ×C→ℝ)(l B ε σ:ℝ)(y:Ω)(ep:0<ε)(ss:σ^2=1)
    (B0:0≤B)(R A M₀:ℝ)(Rp:0<R)(Ap:0<A)
    (X:E→M)(g:ℝ→Cov2)(Fermi:TopologicalSpace.Opens E)(κ μ ν δ:ℝ)
    (mu:0<μ)(nu:0<ν)(dp:0<δ)(φ:E→ℝ)(d:H.actualOutsideOpen)
    (Vphys:Set E)(Vo:IsOpen Vphys):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let O:Set (ℝ×C):=Ioi l×ˢuniv
    let inv:=fun z:ℝ×C=>(z.1,P (-h z) z.2)
    let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
    let K:={x:V| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
    let F:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
    let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
    let v:=fun x:V=>σ*h (-Real.log (c30rTod5FiniteZoomSpaceRadius ε x),a.symm (c30rTod5FiniteZoomSpaceAngle y ε x))
    let j:=actualGraphTiltedRepackImmersion v
    let p:=actualGraphVerticalPhysicalSlope v
    let n:=fun x=>stationaryGraphNormalCoord G p (j x)
    ContMDiff CutModel RModel ∞ u →
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q)) →
    ContMDiffOn I₂ I₂ ∞ a.symm a.target →
    ContMDiffOn PC RModel ∞ h O → (∀z∈O,|h z|≤B) →
    EqOn (u∘e.symm∘inv) h O →
    (∀z∈Z,l< -Real.log (c30rTod5FiniteZoomMaterialRadius ε z) ∧ c30rTod5FiniteZoomMaterialAngle y ε z∈a.target) →
    Z⊆Vphys →
    (∀z∈Vphys,F z∈Fermi→0<axisRead 1 z→
      X (F z)=(N.product (σ*axisRead 0 z,e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius ε z),
        P (-(σ*axisRead 0 z)) (a.symm (c30rTod5FiniteZoomMaterialAngle y ε z))))).val) →
    (∀z∈Fermi,0<z 0→0<z 1→ContMDiffAt NativeSpaceTimeModel STModel ∞ X z) →
    c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Qe X g Fermi κ μ ν ε y Z φ →
    (∀z∈Z,G z 0 0≤ -δ ∧ ((G z)⁻¹) 0 0≤ -δ) →
    c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A M₀ →
    (∀x∈K,0<stationaryGraphPressure G p (j x)) ∧
    ∀x:V,x 0=1→x 1=0→x 2=0→
      -chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M₀:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro O inv Z K F G v j p n us law as hs height read inside Kphys physical Xs geo margin compare
  obtain ⟨W₀,inc,whereabouts,byParam⟩:=geo
  have one:(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
  have sameOldMetric:c30rGlobalSharpTensor Qe 1=H.g:=c30rSharpIdentityAtOriginalParameter Qe
  have bG:c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe 1) μ ν κ ε y=G:=by
    rw [sameOldMetric]
  obtain ⟨gS,_,gr⟩:=byParam 1 one
  change (∀i k,ContDiffOn ℝ ∞ (fun z=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe 1) μ ν κ ε y z i k) W₀) at gS
  rw [bG] at gS
  change (∀z∈W₀,
    let G₁:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe 1) μ ν κ ε y
    IsUnit (G₁ z).det ∧ (G₁ z).transpose=G₁ z ∧
      (∃I:E≃L[ℝ]E,∀a b,chartB G₁ z a b=graphMinkowskiPair (I a) (I b)) ∧
      0<graphActualClockSquare G₁ φ z) at gr
  simp only [bG] at gr
  let W:=(W₀:Set E)∩{z:E|G z 0 0<0}∩Vphys
  have Wo:IsOpen W:=((gS 0 0).continuousOn.isOpen_inter_preimage W₀.isOpen isOpen_Iio).inter Vo
  have ZW:Z⊆W:=fun z hz=>⟨⟨inc hz,(margin z hz).1.trans_lt (neg_lt_zero.mpr dp)⟩,Kphys hz⟩
  have Winc:W⊆W₀:=fun _ m=>m.1.1
  have pos(z:E)(m:z∈W):0<axisRead 1 z:=(whereabouts z (Winc m)).2.1
  have event(z:E)(m:z∈W):X (F z)∈H.outside:=(whereabouts z (Winc m)).2.2.1
  have smooth(z:E)(m:z∈W):ContMDiffAt NativeSpaceTimeModel STModel ∞ X (F z):=by
    obtain ⟨a0,a1,_⟩:=c30rTod5_both_actual_normal_units_and_the_fixed_material_angle_are_the_true_four_slots_of_the_cofinal_positive_zoom
      μ ν κ ε y z
    have r:0<c30rTod5FiniteZoomMaterialRadius ε z:=mul_pos ep (pos z m)
    exact Xs (F z) (whereabouts z (Winc m)).1 (a0.symm ▸ mul_pos (mul_pos r mu) (Real.exp_pos _))
      (a1.symm ▸ mul_pos (mul_pos r nu) (Real.exp_pos _))
  obtain ⟨Y,readY,YS,physicalG⟩:=
    c30rTod5_the_same_original_positive_Rindler_zoom_is_smooth_into_the_actual_exterior_and_reads_its_true_metric_in_the_physical_units
      X d μ ν κ ε y W Wo event smooth
  have table(z:E)(m:z∈W):Y z=N.product (σ*axisRead 0 z,e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius ε z),
        P (-(σ*axisRead 0 z)) (a.symm (c30rTod5FiniteZoomMaterialAngle y ε z)))):=by
    apply Subtype.ext
    exact (readY m).trans (physical z m.2 (whereabouts z (Winc m)).1 (pos z m))
  obtain ⟨_,_,_,_,_,_,coord,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A Rp Ap
  let j₀:=actualGraphTiltedRepackImmersion (fun _:V=>0)
  have sp(x:V)(hx:x∈K):0<x 0 ∧ l< -Real.log (c30rTod5FiniteZoomSpaceRadius ε x) ∧ c30rTod5FiniteZoomSpaceAngle y ε x∈a.target:=by
    have t0:axisRead 0 (j₀ x)=0:=(c30rTod5_the_actual_material_radius_and_angle_of_a_finite_zoom_do_not_depend_on_its_tilted_height
      (fun _:V=>0) x ε y).1
    have xz:j₀ x∈Z:=⟨by rw [t0];exact ⟨neg_nonpos.mpr B0,B0⟩,(coord x).mp hx⟩
    have t1:axisRead 1 (j₀ x)=x 0:=(c30rLead14_actualAxisRepack_symm_reads_all_slots (0,x)).2 0
    have xr:0<x 0:=t1 ▸ (Real.exp_pos _).trans_le xz.2.1.1
    have re:=inside (j₀ x) xz
    obtain ⟨_,rad,ang⟩:=c30rTod5_the_actual_material_radius_and_angle_of_a_finite_zoom_do_not_depend_on_its_tilted_height
      (fun _:V=>0) x ε y
    rw [rad,ang] at re
    exact ⟨xr,re⟩
  obtain ⟨paid,angle⟩:=
    c30rTod5_the_one_actual_bounded_corotating_old_section_pays_its_central_angle_inside_its_true_normal_and_angular_comparison_box
      N Qe e a u P h l B ε σ y ep ss R A M₀ Rp Ap Y G W Wo us law as hs height read
      sp ZW YS table physicalG (fun i k=>(gS i k).mono Winc)
      (fun z m=>(gr z (Winc m)).1.ne_zero) (fun z m=>(gr z (Winc m)).2.1)
      (fun z m=>(gr z (Winc m)).2.2.1) (fun _ m=>m.1.2) compare
  exact ⟨fun x hx=>(paid x hx).1,angle⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_general_finite_comparison_room_measures_the_real_old_section_without_any_local_normal_or_maximality_hypothesis
