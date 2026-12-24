import C30RSeatSpin.OriginalPhysicalTheCompletedNativeAngularSphereUsesTheVerySameEuclideanUnitNormalsAsItsActualQuaternionSecantsR3
import DOC_ACTUAL_UNIT_SPHERE_LIFT_R2

/-! The same counted old end gets the physical Euclidean unit sphere
as its angular target. Only the angular coordinates are re-labelled.
Every original event and log depth, closed deep layer, and original
open tail survives unchanged, including the actual inverse writer. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Topology Tod4 PairedGeometry SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500

private theorem dot_is_the_squared_physical_Euclidean_norm (w : Tangent) :
    ‖(WithLp.toLp 2 w : SpaceModel)‖^2=dot w w := by
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [dot,Fin.sum_univ_three,pow_two]

private theorem unit_secant_iff_physical_spherical_point (w : Tangent) :
    (WithLp.toLp 2 w : SpaceModel)∈(Metric.sphere (0 : SpaceModel) 1) ↔ w∈actualNativeAngularUnitSecantSphere := by
  change dist (WithLp.toLp 2 w : SpaceModel) 0=1 ↔ dot w w=1
  rw [dist_zero_right,←dot_is_the_squared_physical_Euclidean_norm]
  constructor
  · intro h
    rw [h,one_pow]
  · intro h
    calc
      ‖(WithLp.toLp 2 w : SpaceModel)‖=Real.sqrt (‖(WithLp.toLp 2 w : SpaceModel)‖^2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _=1:=by rw [h,Real.sqrt_one]

def actualOriginalNativeAngularMarkingToPhysicalUnitSphere :
    actualTopologicalAngularStandardSphere≃ₜActualEndUnitSphere :=
  actualOriginalMarkedTopologicalSphereToUnitSecantSphere.trans
    { toFun := fun w=>⟨WithLp.toLp 2 w.val,(unit_secant_iff_physical_spherical_point w.val).2 w.property⟩
      invFun := fun y=>⟨y.val.ofLp,(unit_secant_iff_physical_spherical_point y.val.ofLp).1 y.property⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext rfl
      continuous_toFun := ((PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((PiLp.continuous_ofLp 2 (fun _ : Fin 3=>ℝ)).comp continuous_subtype_val).subtype_mk _ }

theorem the_same_counted_inner_angle_has_its_own_physical_sphere_reader_with_no_change_to_any_original_log_depth_event_or_open_or_closed_cut
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (endChart : OpenPartialHomeomorph Q (ℝ×Y)) (lo : ℝ)
    (target : endChart.target=Ioi lo ×ˢ (univ : Set Y))
    (sphere : Y≃ₜactualTopologicalAngularStandardSphere) :
    ∃ (angle : Y≃ₜActualEndUnitSphere) (I : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere)),
      I.source=endChart.source ∧ I.target=Ioi lo ×ˢ (univ : Set ActualEndUnitSphere) ∧
      (∀q,(I q).1=(endChart q).1 ∧ (I q).2=angle (endChart q).2) ∧
      (∀s y,I.symm (s,angle y)=endChart.symm (s,y)) ∧
      (∀d:ℝ,{q | q∈I.source ∧ d≤(I q).1}={q | q∈endChart.source ∧ d≤(endChart q).1} ∧
        {q | q∈I.source ∧ d<(I q).1}={q | q∈endChart.source ∧ d<(endChart q).1}) := by
  let a:=sphere.trans actualOriginalNativeAngularMarkingToPhysicalUnitSphere
  let h:ℝ×Y≃ₜℝ×ActualEndUnitSphere := (Homeomorph.refl ℝ).prodCongr a
  let I:=endChart.trans h.toOpenPartialHomeomorph
  have src:I.source=endChart.source:=by
    ext q
    change q∈endChart.source ∧ endChart q∈(univ : Set (ℝ×Y)) ↔ _
    simp
  have trg:I.target=Ioi lo ×ˢ (univ : Set ActualEndUnitSphere):=by
    ext y
    change y∈(univ : Set (ℝ×ActualEndUnitSphere)) ∧ (y.1,a.symm y.2)∈endChart.target ↔ _
    rw [target]
    simp
  have inv(s:ℝ)(y:Y):I.symm (s,a y)=endChart.symm (s,y):=by
    change endChart.symm (s,a.symm (a y))=endChart.symm (s,y)
    rw [a.symm_apply_apply]
  have r(q:Q):(I q).1=(endChart q).1:=rfl
  refine ⟨a,I,src,trg,fun q=>⟨r q,rfl⟩,inv,?_⟩
  intro d
  constructor <;> ext q <;> simp only [mem_ofPred_eq,src,r]

#print axioms actualOriginalNativeAngularMarkingToPhysicalUnitSphere
#print axioms the_same_counted_inner_angle_has_its_own_physical_sphere_reader_with_no_change_to_any_original_log_depth_event_or_open_or_closed_cut
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

