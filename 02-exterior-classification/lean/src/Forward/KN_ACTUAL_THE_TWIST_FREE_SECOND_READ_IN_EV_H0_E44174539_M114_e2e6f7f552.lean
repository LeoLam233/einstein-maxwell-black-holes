import TOD2_FORWARD_KN_ACTUAL_A_POSITIVELY_ORIENTED_ORIGINAL_SECTION_CHART_KEEPS_ITS_EXACT_COORDINATES_IN_THE_RAW_ADM_EINSTEIN_MAXWELL_SOURCE_AND_THE_FULL_HORIZONTALLY_TRANSFORMED_METRIC_M86
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RADIAL_AND_AXIAL_COORDINATES_ARE_THE_PARTS_OF_THE_SAME_REGISTERED_SECOND_POTENTIAL_AND_DETERMINE_U_EVEN_AT_ZERO_CHARGE_M39
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualDiracSecondPotentialOnTheGenuineSection (H:ClassificationInput (M:=M) (S:=S))
    {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (q:OrbitSpace H.flow H.outside):ℂ:=
  let U:=(1-knActualRawPhysicalMarkedErnst H D (σ q).val)/2
  (-sinAngle (Real.pi/2))*(1-U)/chiAngle U (Real.pi/2)

theorem kn_actual_the_registered_second_potential_used_by_the_Dirac_book_is_the_same_original_scalar_in_every_actual_section_chart_with_its_whole_first_germ
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel):
    let α:=D.a⁻¹
    let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
    let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    (∀x:SpaceModel,s (restTimeWrittenSlice 0 x)=(σ (e.symm x)).val) ∧
      V∘e.symm=(knActualOriginalReducedSecondPotential Er)∘restTimeWrittenSlice 0 ∧
      (fun x=> -(V (e.symm x)).re)=(fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re)∘restTimeWrittenSlice 0 ∧
      (fun x=>(V (e.symm x)).im)=(fun z:E=>(knActualOriginalReducedSecondPotential Er z).im)∘restTimeWrittenSlice 0:=by
  intro α s Er V
  have er(x:SpaceModel):s (restTimeWrittenSlice 0 x)=(σ (e.symm x)).val:=by
    let h:=fun w:OrbitSpace H.flow H.outside=>(D.product.symm (σ w)).1
    have u:=D.orbit (D.product.symm (σ (e.symm x))).1 (D.product.symm (σ (e.symm x))).2
    rw [Prod.mk.eta,D.product.apply_symm_apply,sec] at u
    have ep:(h (e.symm x),e.symm x)=D.product.symm (σ (e.symm x)):=Prod.ext rfl u
    have r:=rest_mass_actual_graph_global_product_true_thin_section D.product h e α x
    have point:D.product (h (e.symm x),e.symm x)=σ (e.symm x):=by rw [ep,D.product.apply_symm_apply]
    exact congrArg Subtype.val (r.trans point)
  have pot(x:SpaceModel):V (e.symm x)=knActualOriginalReducedSecondPotential Er (restTimeWrittenSlice 0 x):=by
    let Pm:M→ℂ:=fun a=>
      let u:ℂ:=(1-knActualRawPhysicalMarkedErnst H D a)/2
      (-sinAngle (Real.pi/2))*(1-u)/chiAngle u (Real.pi/2)
    exact congrArg Pm (er x).symm
  exact ⟨er,funext pot,funext (fun x=>congrArg (fun c:ℂ=> -c.re) (pot x)),funext (fun x=>congrArg Complex.im (pot x))⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_registered_second_potential_used_by_the_Dirac_book_is_the_same_original_scalar_in_every_actual_section_chart_with_its_whole_first_germ
