import integration_tod3.RestActualGraphLapseMassAngular
import integration_tod3.SpinActualSpatialVolumeOverlap
import Mathlib.Tactic.NoncommRing

/-! The real area and conormal on a physical graph sphere cancel
their common inverse-metric radial factor. The native angular
current is therefore the genuine metric flux, not a Euclidean
replacement of the mass surface integral. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Matrix
open scoped Topology BigOperators Matrix ContDiff
noncomputable section
set_option autoImplicit false

def restMassNativeSphereTangentGramArea (h J : SpinRealMatrix) : ℝ :=
  let H := J.transpose*h*J
  Real.sqrt (H 1 1*H 2 2-H 1 2*H 2 1)

def restMassNativeRadialInverseNormalSquare (h J : SpinRealMatrix) : ℝ :=
  (J.transpose*h⁻¹*J) 0 0

theorem rest_mass_graph_sphere_tangent_minor_is_radial_conormal
    (h J : SpinRealMatrix) (hD : 0<h.det) (euclideanFrame : J.transpose*J=1) :
    let H := J.transpose*h*J
    H 1 1*H 2 2-H 1 2*H 2 1=h.det*restMassNativeRadialInverseNormalSquare h J := by
  let H := J.transpose*h*J
  have D := congrArg Matrix.det euclideanFrame
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at D
  have Junit : IsUnit J.det := isUnit_iff_ne_zero.mpr (by
    intro h0
    rw [h0,zero_mul] at D
    exact zero_ne_one D)
  have hunit := isUnit_iff_ne_zero.mpr hD.ne'
  have Jinv : J⁻¹=J.transpose := Matrix.inv_eq_left_inv euclideanFrame
  have Jprod : J*J.transpose=1 := by rw [←Jinv,Matrix.mul_nonsing_inv J Junit]
  have hH : H.det=h.det := by
    unfold H
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    calc
      _=(J.det*J.det)*h.det := by ring
      _=_ := by rw [D,one_mul]
  have HI : H⁻¹=J.transpose*h⁻¹*J := by
    apply Matrix.inv_eq_left_inv
    change (J.transpose*h⁻¹*J)*(J.transpose*h*J)=1
    calc
      _=J.transpose*(h⁻¹*(J*J.transpose)*h)*J := by noncomm_ring
      _=_ := by rw [Jprod,mul_one,Matrix.nonsing_inv_mul h hunit,Matrix.mul_one,euclideanFrame]
  have E : (H⁻¹) 0 0=H.det⁻¹*(H.updateRow 0 (Pi.single 0 1)).det := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    change H.det⁻¹*H.adjugate 0 0=_
    rw [Matrix.adjugate_apply]
  have T : (H.updateRow 0 (Pi.single 0 1)).det=H 1 1*H 2 2-H 1 2*H 2 1 := by
    rw [Matrix.det_fin_three]
    norm_num [Matrix.updateRow_apply,Pi.single_apply]
  change H 1 1*H 2 2-H 1 2*H 2 1=h.det*(J.transpose*h⁻¹*J) 0 0
  rw [←HI,E,hH,T]
  field_simp [hD.ne']

theorem rest_mass_graph_sphere_exact_area_factor
    (h J : SpinRealMatrix) (hD : 0<h.det) (orth : J.transpose*J=1) :
    restMassNativeSphereTangentGramArea h J=
      Real.sqrt h.det*Real.sqrt (restMassNativeRadialInverseNormalSquare h J) := by
  change Real.sqrt ((J.transpose*h*J) 1 1*(J.transpose*h*J) 2 2-
    (J.transpose*h*J) 1 2*(J.transpose*h*J) 2 1)=_
  rw [rest_mass_graph_sphere_tangent_minor_is_radial_conormal h J hD orth,Real.sqrt_mul hD.le]

theorem rest_mass_graph_sphere_physical_area_normal_product
    (h J : SpinRealMatrix) (hD : 0<h.det) (orth : J.transpose*J=1)
    (n : Ix3→ℝ) (readN : ∀ i,n i=J i 0)
    (normal : 0<∑ i : Ix3,n i*(h⁻¹ *ᵥ n) i)
    (Z : Ix3→ℝ) (r : ℝ) :
    let s := Real.sqrt (restMassNativeRadialInverseNormalSquare h J)
    let ν := fun i=>(h⁻¹ *ᵥ n) i/s
    r^2*restMassNativeSphereTangentGramArea h J*
      (∑ i : Ix3,∑ j : Ix3,Z i*h i j*ν j)=
        r^2*Real.sqrt h.det*(∑ i : Ix3,Z i*n i) := by
  let s := Real.sqrt (restMassNativeRadialInverseNormalSquare h J)
  let ν := fun i=>(h⁻¹ *ᵥ n) i/s
  have readQ : restMassNativeRadialInverseNormalSquare h J=
      ∑ i : Ix3,n i*(h⁻¹ *ᵥ n) i := by
    unfold restMassNativeRadialInverseNormalSquare
    rw [mul_assoc,Matrix.mul_apply]
    simp only [Matrix.transpose_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,←readN]
  have s0 : 0<s := Real.sqrt_pos_of_pos (readQ.symm ▸ normal)
  have hU := isUnit_iff_ne_zero.mpr hD.ne'
  have P : h *ᵥ ν=fun i=>n i/s := by
    have D : (h*h⁻¹) *ᵥ n=n := by rw [Matrix.mul_nonsing_inv h hU,Matrix.one_mulVec]
    rw [←Matrix.mulVec_mulVec] at D
    funext i
    have E := congrFun D i
    simp only [Matrix.mulVec,dotProduct] at E ⊢
    change (∑ j : Ix3,h i j*((h⁻¹ *ᵥ n) j/s))=n i/s
    simp_rw [←mul_div_assoc,←Finset.sum_div]
    simpa only [Matrix.mulVec,dotProduct] using congrArg (fun w : ℝ=>w/s) E
  have T (i : Ix3) :
      (∑ j : Ix3,Z i*h i j*ν j)=Z i*(n i/s) := by
    have E := congrFun P i
    change (∑ j : Ix3,h i j*ν j)=n i/s at E
    rw [←E,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  change r^2*restMassNativeSphereTangentGramArea h J*
      (∑ i : Ix3,∑ j : Ix3,Z i*h i j*ν j)= r^2*Real.sqrt h.det*(∑ i : Ix3,Z i*n i)
  rw [rest_mass_graph_sphere_exact_area_factor h J hD orth]
  change r^2*(Real.sqrt h.det*s)*(∑ i : Ix3,∑ j : Ix3,Z i*h i j*ν j)=_
  simp_rw [T, ←mul_div_assoc,←Finset.sum_div]
  field_simp [s0.ne']

#print axioms rest_mass_graph_sphere_tangent_minor_is_radial_conormal
#print axioms rest_mass_graph_sphere_exact_area_factor
#print axioms rest_mass_graph_sphere_physical_area_normal_product
end
end EMClassification.Tod3.RestHarmonic
