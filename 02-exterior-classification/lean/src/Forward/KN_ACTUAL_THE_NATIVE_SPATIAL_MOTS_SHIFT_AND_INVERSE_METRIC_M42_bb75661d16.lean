import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_MAGNETIC_POTENTIAL_TIME_ROW_IS_THE_INTERIOR_PRODUCT_OF_THE_SAME_PHYSICAL_SPATIAL_ELECTRIC_HODGE_BY_THE_ROTATING_SHIFT_M42
import integration_tod3.StationaryActualCoordinateEM

/-! The true sign agrees with db=i_X(*_h du)=*_h(du wedge X-flat).
The result is stated on a native moving covariant spatial chart, not
just an orthonormal model frame. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem kn_actual_oriented_spatial_twoform_contracted_by_the_measured_shift_is_the_correct_signed_covariant_cross
    (C:FourMatrix) (V X:Tangent) (r:ℝ) (alt:C.transpose= -C)
    (cyclic:∀i:Ix3,C (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ=r*V i) (i:Ix3):
    (∑k:Ix3,X k*C k.succ i.succ)=r*cross3 V X i := by
  have flip (i j:Ix4):C i j= -C j i:=congrArg (fun m:FourMatrix=>m j i) alt
  have dia (j:Ix4):C j j=0:=by linarith only [flip j j]
  have a:C 2 3=r*V 0:=cyclic 0
  have b:C 3 1=r*V 1:=cyclic 1
  have c:C 1 2=r*V 2:=cyclic 2
  have ar:C 3 2= -(r*V 0):=(flip 3 2).trans (congrArg Neg.neg a)
  have br:C 1 3= -(r*V 1):=(flip 1 3).trans (congrArg Neg.neg b)
  have cr:C 2 1= -(r*V 2):=(flip 2 1).trans (congrArg Neg.neg c)
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [cross3,dia,a,b,c,ar,br,cr] <;> ring

theorem kn_actual_the_genuine_shifted_electric_wedge_pays_exactly_the_full_oriented_Cartan_cross_read_at_every_native_point
    (N:ℝ) (h:SpinRealMatrix) (p X:Tangent) (np:0<N) (hp:0<h.det) (i:Ix3):
    let g:=actualRecoveryStaticBlock (N^2) h
    let F:=actualRecoveryStaticElectricSlots (-N) p
    let J:=knActualUnitDetADMShear X
    let G:=J.transpose*g*J
    physicalPointDual G F 1 0 i.succ=Real.sqrt h.det*cross3 (h⁻¹ *ᵥ p) X i := by
  intro g F J G
  let C:=physicalPointDual G F 1
  have eq:C=hodgeTwo (fun _=>G) (fun _=>F) 0:=by
    ext a b
    simpa only [one_mul] using physicalPointDual_eq_coord (fun _=>G) (fun _=>F) 0 1 a b
  have alt:C.transpose= -C:=by rw [eq];exact actual_hodge_chartMatrix_skew (fun _=>G) (fun _=>F) 0
  have cy (j:Ix3):C (horizontalCyclicFirst j).succ (horizontalCyclicSecond j).succ=
      Real.sqrt h.det*((h⁻¹ *ᵥ p) j):=kn_actual_the_original_spatial_Hodge_flux_of_the_true_electric_wedge_is_independent_of_every_rotating_shift_component N h X p np hp j
  exact (kn_actual_rotating_dual_time_row_is_contraction_by_the_same_measured_spatial_shift_not_an_independent_twist_gradient N h p X np hp i).trans
    (kn_actual_oriented_spatial_twoform_contracted_by_the_measured_shift_is_the_correct_signed_covariant_cross C (h⁻¹ *ᵥ p) X (Real.sqrt h.det) alt cy i)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_shifted_electric_wedge_pays_exactly_the_full_oriented_Cartan_cross_read_at_every_native_point
