
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7
import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVATIONS_SMOOTH_R6
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4

/-! The five native velocities contain four independent coordinates
of one actual written chart, including at an angular pole. Their
differential is injective on the actual tangent space. -/
namespace EMClassification.KNConverse
open Set Filter Function
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "F" => SpaceTimeModel

theorem kn_actual_BL_chosen_published_chart_coordinate_reads_native_observations
    (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) := actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ p:KNExteriorCarrier P,∃ I:Ix4→Fin 5,∃ s:Ix4→ℝ,
      ∀ z:KNExteriorCarrier P,∀ i:Ix4, (extChartAt STModel p z) i=s i*knExteriorGenuineObservations P (I i) z := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) := actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀ p:KNExteriorCarrier P,∃ I:Ix4→Fin 5,∃ s:Ix4→ℝ,
      ∀ z:KNExteriorCarrier P,∀ i:Ix4, (extChartAt STModel p z) i=s i*knExteriorGenuineObservations P (I i) z
  intro p
  obtain ⟨j,b,_,E⟩:=knActualProduct_chart_reads_original_tuple (knExteriorOpenRadial P) p
  let Q:=knActualCyclicPoleMove j
  let σ:ℝ:=if b then 1 else -1
  let I:Ix4→Fin 5:=![0,1,(Q 0).succ.succ,(Q 1).succ.succ]
  let s:Ix4→ℝ:=![1,1,1,σ]
  refine ⟨I,s,fun z i=>?_⟩
  have H : extChartAt STModel p z=knProductToPublishedModel
      (z.1,z.2.1.val,knActualSphereHemisphereChart j b z.2.2) := by
    change knProductToPublishedModel (chartAt KNFourProductModel p z)=_
    exact congrArg (fun x:KNFourProductModel=>knProductToPublishedModel x) (E z)
  rw [H]
  obtain ⟨E₀,E₁,E₂,E₃⟩:=kn_actual_product_to_published_fixed_axis_values
    (z.1,z.2.1.val,knActualSphereHemisphereChart j b z.2.2)
  fin_cases i
  · exact E₀.trans (one_mul _).symm
  · exact E₁.trans (one_mul _).symm
  · exact E₂.trans (one_mul _).symm
  · exact E₃

theorem kn_actual_original_native_BL_velocity_injective_on_its_true_tangent
    (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) := actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ p:KNExteriorCarrier P,Injective (knActualNativeBLVelocity P p) := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNExteriorCarrier P) :=
    kn_actual_exterior_carrier_manifold P
  let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) := actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ (KNExteriorCarrier P) :=
    actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change ∀ p:KNExteriorCarrier P,Injective (knActualNativeBLVelocity P p)
  intro p
  let e:=extChartAt STModel p
  have hp:p∈e.source := mem_extChartAt_source p
  have hT:e p∈e.target := e.map_source hp
  have e0:e.symm (e p)=p := e.left_inv hp
  have C : ∀ i:Fin 5,ContMDiff STModel RModel ∞ (knExteriorGenuineObservations P i) :=
    kn_actual_native_observations_smooth_in_published_atlas P
  obtain ⟨I,s,read⟩:=kn_actual_BL_chosen_published_chart_coordinate_reads_native_observations P p
  have invC : ContMDiffAt (modelWithCornersSelf ℝ F) STModel ∞ e.symm (e p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hT)
  have invD : MDifferentiableAt (modelWithCornersSelf ℝ F) STModel e.symm (e p) :=
    invC.mdifferentiableAt (by simp)
  have zero (v:TVec p) (h:knActualNativeBLVelocity P p v=0) : v=0 := by
    let u:=chartForward p p v
    have uv : chartBackward p p u=v := chartBackward_forward p p hp v
    have Rd (i:Fin 5) : mfderiv STModel RModel (knExteriorGenuineObservations P i) p v=0 := by
      rw [←(kn_actual_full_native_velocity_reads_true_scalar_differentials P p v).2.2.2 i,h]
      exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
    have Z (i:Ix4) : axisRead i u=0 := by
      let f:=knExteriorGenuineObservations P (I i)
      have df : MDifferentiableAt STModel RModel f (e.symm (e p)) := by rw [e0];exact (C (I i)).contMDiffAt.mdifferentiableAt (by simp)
      have ee : axisRead i=ᶠ[𝓝 (e p)] fun y=>s i*f (e.symm y) := by
        filter_upwards [(isOpen_extChartAt_target p).mem_nhds hT] with z Z
        have E := read (e.symm z) i
        rwa [e.right_inv Z] at E
      have H₁ := (mdifferentiableAt_iff_differentiableAt.mp (df.comp (e p) invD)).hasFDerivAt
      have H₂ := (H₁.const_mul (s i)).congr_of_eventuallyEq ee
      have eq := congrArg (fun L:F→L[ℝ]ℝ=>L u) H₂.fderiv
      change fderiv ℝ (axisRead i) (e p) u=s i * fderiv ℝ (f∘e.symm) (e p) u at eq
      rw [(axisRead i).fderiv,←mfderiv_eq_fderiv,mfderiv_comp (e p) df invD,e0] at eq
      change axisRead i u = s i * (show ℝ from mfderiv STModel RModel f p (chartBackward p p u)) at eq
      rw [uv] at eq
      have h0 : (show ℝ from mfderiv STModel RModel f p v)=0 := Rd (I i)
      exact eq.trans (by rw [h0,mul_zero])
    have U : u=0 := by
      apply PiLp.ext
      exact Z
    rw [U,map_zero] at uv
    exact uv.symm
  intro v w h
  have E : knActualNativeBLVelocity P p (v-w)=0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (zero _ E)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_BL_chosen_published_chart_coordinate_reads_native_observations
#print axioms EMClassification.KNConverse.kn_actual_original_native_BL_velocity_injective_on_its_true_tangent
