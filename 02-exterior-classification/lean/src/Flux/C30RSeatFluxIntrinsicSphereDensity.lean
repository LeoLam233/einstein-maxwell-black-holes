import integration_tod3.RestActualMassSphereAreaConormal
import _native_ldh_flux_15.C30RSeatFluxSelectedMetric

/-! Match a scalar flux test to its actual spherical normal and area.
Only the genuine radial direction survives in the weighted flux. A choice
of the other two angular legs need not be globally continuous or measurable:
the resulting density is the continuous physical coordinate density of
the same current on the actual spherical family. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 SpinClifford PairedGeometry RestHarmonic
open EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

def actualC30RNativeSphereConormalLength (h:SpinRealMatrix) (ω:V3):ℝ:=
  Real.sqrt (dot3 ω (h⁻¹ *ᵥ ω))

def actualC30RNativeSphereOutwardUnitFrame (h:SpinRealMatrix) (ω:V3):V3:=
  actualSpinCoframe h *ᵥ (fun i=>(h⁻¹ *ᵥ ω) i/actualC30RNativeSphereConormalLength h ω)

theorem the_actual_spherical_conormal_in_the_same_physical_frame_is_unit_and_its_weighted_flux_is_independent_of_every_angular_leg_choice
    (h J:SpinRealMatrix) (ω:V3) (r:ℝ)
    (sym:∀i j,h i j=h j i) (pos:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (radial:ω≠0) (orth:J.transpose*J=1) (read:∀i,ω i=J i 0):
    let n:=actualC30RNativeSphereOutwardUnitFrame h ω
    sq3 n=1 ∧ ∀X:V3,
      r^2*restMassNativeSphereTangentGramArea h J*dot3 n X=
        r^2*Real.sqrt h.det*dot3 (actualSpinFrame h *ᵥ X) ω := by
  intro n
  let C:=actualSpinCoframe h
  let F:=actualSpinFrame h
  let x:=h⁻¹ *ᵥ ω
  let ℓ:=actualC30RNativeSphereConormalLength h ω
  let u:V3:=fun i=>x i/ℓ
  obtain ⟨gh,P⟩:=actual_spin_coframe_gram_positive h sym pos
  have det:0<h.det:=by rw [←gh,Matrix.det_mul,Matrix.det_transpose];exact mul_pos P P
  have hx:h *ᵥ x=ω:=by unfold x;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det.ne'),Matrix.one_mulVec]
  have nx:x≠0:=by intro z;rw [z,Matrix.mulVec_zero] at hx;exact radial hx.symm
  have quad:dot3 x (h *ᵥ x)=spinPhysicalQuadratic h x:=by
    simp [spinPhysicalQuadratic,dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  have dotSym (a b:V3):dot3 a b=dot3 b a:=by simp [dot3,Fin.sum_univ_three] <;> ring
  have raw:0<dot3 ω x:=by rw [dotSym ω x,←hx,quad];exact pos x nx
  have q:(∑i:Ix3,ω i*x i)=dot3 ω x:=by simp [dot3,Fin.sum_univ_three] <;> ring
  have con:restMassNativeRadialInverseNormalSquare h J=dot3 ω x:=by
    unfold restMassNativeRadialInverseNormalSquare x
    rw [mul_assoc,Matrix.mul_apply]
    simp only [Matrix.transpose_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,←read,dot3,Fin.sum_univ_three] <;> ring
  have ell:0<ℓ:=Real.sqrt_pos.2 raw
  have ell2:ℓ^2=dot3 x (h *ᵥ x):=by
    change (Real.sqrt (dot3 ω x))^2=_
    rw [Real.sq_sqrt raw.le,hx,dotSym ω x]
  have um:u=ℓ⁻¹ • x:=by funext i;simp [u,div_eq_mul_inv,mul_comm]
  have length:dot3 u (h *ᵥ u)=1:=by
    rw [um,Matrix.mulVec_smul]
    calc
      _=ℓ⁻¹*ℓ⁻¹*dot3 x (h *ᵥ x):=by simp [dot3,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] <;> ring
      _=1:=by rw [←ell2];field_simp [ell.ne'] <;> ring
  have co:C*F=1:=(actual_spin_coframe_dual_exact h sym pos).1
  have nread:n=C *ᵥ u:=rfl
  refine ⟨?_,?_⟩
  · have sq:sq3 n=dot3 n n:=by simp [sq3,dot3,Fin.sum_univ_three] <;> ring
    rw [sq,nread,dot_on_transposed_legs,Matrix.mulVec_mulVec,show C.transpose*C=h from gh,length]
  intro X
  let Z:=F *ᵥ X
  have cz:C *ᵥ Z=X:=by unfold Z;rw [Matrix.mulVec_mulVec,co,Matrix.one_mulVec]
  have rd:dot3 n X=(∑i:Ix3,∑j:Ix3,Z i*h i j*u j):=by
    calc
      _=dot3 (C *ᵥ Z) (C *ᵥ u):=by rw [cz,←nread];exact dotSym n X
      _=dot3 Z (h *ᵥ u):=by rw [dot_on_transposed_legs,Matrix.mulVec_mulVec,show C.transpose*C=h from gh]
      _=_:=by simp [dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  have field:=rest_mass_graph_sphere_physical_area_normal_product h J det orth ω read (q.symm ▸ raw) Z r
  have cl:Real.sqrt (restMassNativeRadialInverseNormalSquare h J)=ℓ:=by rw [con];rfl
  dsimp only at field
  rw [cl] at field
  have radialDot : (∑ i:Ix3, Z i*ω i)=dot3 Z ω := by
    simp [dot3,Fin.sum_univ_three] <;> ring
  change r^2*restMassNativeSphereTangentGramArea h J*(∑ i:Ix3,∑ j:Ix3,Z i*h i j*u j)
    =r^2*Real.sqrt h.det*(∑ i:Ix3,Z i*ω i) at field
  rw [rd]
  change r^2*restMassNativeSphereTangentGramArea h J*(∑ i:Ix3,∑ j:Ix3,Z i*h i j*u j)
    =r^2*Real.sqrt h.det*dot3 Z ω
  rw [radialDot] at field
  exact field

theorem on_a_true_spherical_family_the_weighted_flux_is_continuous_from_the_actual_coordinate_current_even_if_angular_legs_are_not_continuously_selected
    {Y:Type*} [TopologicalSpace Y] (h J:Y→SpinRealMatrix) (ω:Y→V3) (r:Y→ℝ) (X:Y→V3)
    (sym:∀a i j,h a i j=h a j i) (pos:∀a (v:Tangent),v≠0→0<spinPhysicalQuadratic (h a) v)
    (radial:∀a,ω a≠0) (orth:∀a,(J a).transpose*J a=1) (read:∀a i,ω a i=J a i 0)
    (hc:Continuous h) (ωc:Continuous ω) (rc:Continuous r)
    (field:Continuous (fun a=>actualSpinFrame (h a) *ᵥ X a)) :
    Continuous (fun a=>(r a)^2*restMassNativeSphereTangentGramArea (h a) (J a)*
      dot3 (actualC30RNativeSphereOutwardUnitFrame (h a) (ω a)) (X a)) := by
  let Z:=fun a=>actualSpinFrame (h a) *ᵥ X a
  have same (a:Y): (r a)^2*restMassNativeSphereTangentGramArea (h a) (J a)*
      dot3 (actualC30RNativeSphereOutwardUnitFrame (h a) (ω a)) (X a)=
      (r a)^2*Real.sqrt (h a).det*dot3 (Z a) (ω a):=
    (the_actual_spherical_conormal_in_the_same_physical_frame_is_unit_and_its_weighted_flux_is_independent_of_every_angular_leg_choice
      (h a) (J a) (ω a) (r a) (sym a) (pos a) (radial a) (orth a) (read a)).2 (X a)
  rw [funext same]
  have ch(i j:Ix3):Continuous (fun a=>h a i j):=(continuous_apply j).comp ((continuous_apply i).comp hc)
  have cw(i:Ix3):Continuous (fun a=>ω a i):=(continuous_apply i).comp ωc
  have cz(i:Ix3):Continuous (fun a=>Z a i):=(continuous_apply i).comp field
  have cd:Continuous (fun a=>(h a).det):=by simp only [Matrix.det_fin_three];fun_prop
  have cb:Continuous (fun a=>dot3 (Z a) (ω a)):=by simp only [dot3,Fin.sum_univ_three];fun_prop
  exact ((rc.pow 2).mul (Real.continuous_sqrt.comp cd)).mul cb

#print axioms the_actual_spherical_conormal_in_the_same_physical_frame_is_unit_and_its_weighted_flux_is_independent_of_every_angular_leg_choice
#print axioms on_a_true_spherical_family_the_weighted_flux_is_continuous_from_the_actual_coordinate_current_even_if_angular_legs_are_not_continuously_selected
end
end EMClassification.Tod3.C30RSeatFlux
