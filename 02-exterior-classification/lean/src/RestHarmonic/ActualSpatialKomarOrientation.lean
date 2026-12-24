import integration_tod3.RestActualFoliationVolume

/-! The physical section orientation is inherited by adjoining the
same stationary generator to its three written tangent columns.
The ambient and section Jacobian signs then satisfy precisely the
signed spatial cyclic-current transition, even across reversing
coordinate choices. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassActualSpatialBlockExtended (J : Matrix Ix3 Ix3 ℝ) : Matrix Ix4 Ix4 ℝ :=
  (Matrix.of (fun (i j : Ix4)=>Fin.cases (0:ℝ) (fun a : Ix3=>Fin.cases (0:ℝ) (J a) j) i)).updateRow
    0 (Pi.single 0 1)

theorem rest_mass_actual_spatial_block_extended_det (J : Matrix Ix3 Ix3 ℝ) :
    (restMassActualSpatialBlockExtended J).det=J.det := by
  unfold restMassActualSpatialBlockExtended
  rw [rest_mass_ADM_spatial_minor_reads_same_matrix]
  rfl

def restMassActualDetOrientation (x : ℝ) : ℝ := x/|x|

theorem rest_mass_actual_det_orientation_product (x y : ℝ) :
    restMassActualDetOrientation (x*y)=restMassActualDetOrientation x*restMassActualDetOrientation y := by
  unfold restMassActualDetOrientation
  rw [abs_mul,mul_div_mul_comm]

theorem rest_mass_actual_det_orientation_squared {x : ℝ} (h : x≠0) :
    restMassActualDetOrientation x*restMassActualDetOrientation x=1 := by
  unfold restMassActualDetOrientation
  rw [←mul_div_mul_comm,←abs_mul,abs_of_pos (mul_self_pos.mpr h)]
  exact div_self (mul_ne_zero h h)

theorem rest_mass_actual_spatial_sign_change_from_same_stationary_column
    (K E G : Matrix Ix4 Ix4 ℝ) (J : Matrix Ix3 Ix3 ℝ)
    (frame : K*E=G*restMassActualSpatialBlockExtended J)
    (σ τ : ℝ) (ambient : σ*K.det=τ*|K.det|)
    (k0 : K.det≠0) (j0 : J.det≠0) :
    (σ*restMassActualDetOrientation E.det)*J.det=
      (τ*restMassActualDetOrientation G.det)*|J.det| := by
  have H := congrArg Matrix.det frame
  rw [Matrix.det_mul,Matrix.det_mul,rest_mass_actual_spatial_block_extended_det] at H
  have B := congrArg restMassActualDetOrientation H
  simp only [rest_mass_actual_det_orientation_product] at B
  have a : σ*restMassActualDetOrientation K.det=τ := by
    unfold restMassActualDetOrientation
    rw [←mul_div_assoc,ambient,mul_div_cancel_right₀ _ (abs_ne_zero.mpr k0)]
  have Jj : restMassActualDetOrientation J.det*restMassActualDetOrientation J.det=1 :=
    rest_mass_actual_det_orientation_squared j0
  have Kk : restMassActualDetOrientation K.det*restMassActualDetOrientation K.det=1 :=
    rest_mass_actual_det_orientation_squared k0
  have E' : restMassActualDetOrientation E.det*restMassActualDetOrientation J.det=
      restMassActualDetOrientation K.det*restMassActualDetOrientation G.det := by
    calc
      _=(restMassActualDetOrientation K.det*restMassActualDetOrientation K.det)*
        (restMassActualDetOrientation E.det*restMassActualDetOrientation J.det) := by rw [Kk,one_mul]
      _=restMassActualDetOrientation K.det*
        ((restMassActualDetOrientation K.det*restMassActualDetOrientation E.det)*
          restMassActualDetOrientation J.det) := by ring
      _=restMassActualDetOrientation K.det*restMassActualDetOrientation G.det := by
        rw [B,mul_assoc (restMassActualDetOrientation G.det),Jj,mul_one]
  calc
    _=(σ*restMassActualDetOrientation E.det)*(restMassActualDetOrientation J.det*|J.det|) := by
      unfold restMassActualDetOrientation
      rw [div_mul_cancel₀ _ (abs_ne_zero.mpr j0)]
    _=σ*(restMassActualDetOrientation E.det*restMassActualDetOrientation J.det)*|J.det| := by ring
    _=_ := by rw [E',←mul_assoc σ,a]

#print axioms rest_mass_actual_spatial_block_extended_det
#print axioms rest_mass_actual_spatial_sign_change_from_same_stationary_column
end
end EMClassification.Tod3.RestHarmonic
