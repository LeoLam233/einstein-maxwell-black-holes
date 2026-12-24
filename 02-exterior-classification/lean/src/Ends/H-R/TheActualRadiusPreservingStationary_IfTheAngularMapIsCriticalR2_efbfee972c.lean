import C30RSeatEndsNativeSignedRoom
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
set_option autoImplicit false

/-- The angular recut is a rank-one correction of the identity, not in
general invertible. Compute the determinant with the original three
Cartesian axes, including when it vanishes. -/
theorem the_true_three_dimensional_rank_one_angular_clock_correction_has_determinant_one_minus_the_height_derivative
    (Y:SpaceModel)(l:SpaceModel→L[ℝ]ℝ):
    ((ContinuousLinearMap.id ℝ SpaceModel)-l.smulRight Y).det=1-l Y:=by
  let L:SpaceModel→L[ℝ]SpaceModel:=ContinuousLinearMap.id ℝ SpaceModel-l.smulRight Y
  have entry(i j:Ix3):actualSpatialTransferMatrix L i j=
      (if i=j then 1 else 0)-(l (endUnitAxis j))*Y i:=by
    rw [actual_spatial_transfer_axis]
    change (endUnitAxis j) i-l (endUnitAxis j)*Y i=_
    simp [endUnitAxis,eq_comm]
  have eval:l Y=∑i:Ix3,Y i*l (endUnitAxis i):=by
    have r:=congrArg l (sum_smul_endUnitAxis Y)
    simp only [map_sum,map_smul,smul_eq_mul] at r
    exact r.symm
  change L.det=1-l Y
  rw [←actual_spatial_transfer_det L,Matrix.det_fin_three,eval,Fin.sum_univ_three]
  simp only [entry]
  norm_num <;> ring

/-- `F(t,z)` is the actual receiving chart of the reference evaluated
after the angular translation by time t. The only time/spatial
derivative identity is obtained here from the genuine local group law
`F(t+s,x)=F(t,orbit(s))`. The fixed-time Jacobian and the moving one
are compared in exactly the same original source and target chart; no
angular orientation, inverse of the moving map or regular-value
hypothesis is required. -/
theorem the_actual_signed_jacobian_after_the_true_height_dependent_material_translation_is_its_frozen_time_signed_jacobian_times_one_minus_the_original_directional_height_derivative
    (F:ℝ×SpaceModel→SpaceModel)(h:SpaceModel→ℝ)(x:SpaceModel)
    (orbit:ℝ→SpaceModel)(Y:SpaceModel)(o₀:orbit 0=x)(os:HasDerivAt orbit Y 0)
    (hs:DifferentiableAt ℝ h x)(fs:DifferentiableAt ℝ F (-h x,x))
    (action:(fun s:ℝ=>F (-h x+s,x))=ᶠ[𝓝 0] (fun s:ℝ=>F (-h x,orbit s))):
    let frozen:=fun z:SpaceModel=>F (-h x,z)
    let moving:=fun z:SpaceModel=>F (-h z,z)
    fderiv ℝ moving x=(fderiv ℝ frozen x).comp
        (ContinuousLinearMap.id ℝ SpaceModel-(fderiv ℝ h x).smulRight Y) ∧
      (fderiv ℝ moving x).det=(1-fderiv ℝ h x Y)*(fderiv ℝ frozen x).det:=by
  intro frozen moving
  let t:=-h x
  let w:ℝ×SpaceModel:=(t,x)
  let D:=fderiv ℝ F w
  let i:=ContinuousLinearMap.inr ℝ ℝ SpaceModel
  let A:SpaceModel→L[ℝ]SpaceModel:=D.comp i
  let B:=fderiv ℝ h x
  let R:=ContinuousLinearMap.id ℝ SpaceModel-B.smulRight Y
  have cs:HasFDerivAt (fun z:SpaceModel=>(t,z)) i x:=
    (hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)
  have fixed:fderiv ℝ frozen x=A:=(fs.hasFDerivAt.comp x cs).fderiv
  have qt:HasDerivAt (fun s:ℝ=>(t+s,x)) ((1:ℝ),(0:SpaceModel)) 0:=
    ((hasDerivAt_id' 0).const_add t).prodMk (hasDerivAt_const _ _)
  have qy:HasDerivAt (fun s:ℝ=>(t,orbit s)) ((0:ℝ),Y) 0:=
    (hasDerivAt_const _ _).prodMk os
  have fs₁:HasFDerivAt F D (t+(0:ℝ),x):=by rw [add_zero];exact fs.hasFDerivAt
  have fs₂:HasFDerivAt F D (t,orbit 0):=by rw [o₀];exact fs.hasFDerivAt
  have col:D ((1:ℝ),(0:SpaceModel))=D ((0:ℝ),Y):=by
    have l:HasDerivAt (fun s:ℝ=>F (t+s,x)) (D ((1:ℝ),(0:SpaceModel))) 0:=fs₁.comp_hasDerivAt _ qt
    have r:HasDerivAt (fun s:ℝ=>F (t,orbit s)) (D ((0:ℝ),Y)) 0:=fs₂.comp_hasDerivAt _ qy
    exact l.unique (r.congr_of_eventuallyEq action)
  have pair:HasFDerivAt (fun z:SpaceModel=>(-h z,z))
      ((-B).prod (ContinuousLinearMap.id ℝ SpaceModel)) x:=
    hs.hasFDerivAt.neg.prodMk (hasFDerivAt_id _)
  let q : SpaceModel → ℝ × SpaceModel := fun z => (-h z,z)
  have full : HasFDerivAt F D (q x) := fs.hasFDerivAt
  have jpair : HasFDerivAt q ((-B).prod (ContinuousLinearMap.id ℝ SpaceModel)) x := pair
  have J : HasFDerivAt (F ∘ q) (D.comp ((-B).prod (ContinuousLinearMap.id ℝ SpaceModel))) x :=
    full.comp x jpair
  have raw : fderiv ℝ moving x = D.comp ((-B).prod (ContinuousLinearMap.id ℝ SpaceModel)) := J.fderiv
  have jet:fderiv ℝ moving x=(fderiv ℝ frozen x).comp R:=by
    rw [raw,fixed]
    apply ContinuousLinearMap.ext
    intro v
    have ar:((-B v),v)=((0:ℝ),v)-(B v) • ((1:ℝ),(0:SpaceModel)):=by
      apply Prod.ext <;> simp [smul_eq_mul]
    change D (-(B v),v)=D (0,v-B v • Y)
    rw [ar,map_sub,map_smul,col]
    have br:((0:ℝ),v-B v • Y)=((0:ℝ),v)-(B v) • ((0:ℝ),Y):=by
      apply Prod.ext <;> simp
    rw [br,map_sub,map_smul]
  refine ⟨jet,?_⟩
  rw [jet]
  have mult:( (fderiv ℝ frozen x).comp R).det=(fderiv ℝ frozen x).det*R.det:=by
    change LinearMap.det ((fderiv ℝ frozen x).toLinearMap.comp R.toLinearMap)=_
    exact LinearMap.det_comp _ _
  rw [mult,show R.det=1-B Y from the_true_three_dimensional_rank_one_angular_clock_correction_has_determinant_one_minus_the_height_derivative Y B,mul_comm]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_signed_jacobian_after_the_true_height_dependent_material_translation_is_its_frozen_time_signed_jacobian_times_one_minus_the_original_directional_height_derivative
