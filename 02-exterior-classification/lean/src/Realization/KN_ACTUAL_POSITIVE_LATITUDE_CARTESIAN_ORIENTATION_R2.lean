
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_ORIENTED_Q_SPHERE_R4
import TOD2_REALIZATION_KN_ACTUAL_PRODUCT_ORIENTATION_DETERMINANT_COCYCLE_R4

/-! The true positive-latitude coordinate frame has determinant
(r-M)² in the same original shifted Cartesian coordinates. -/
namespace EMClassification.KNConverse
open Set Function Matrix
open scoped BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1860000
local notation "Mat4" => Matrix Ix4 Ix4 ℝ

def knActualLatitudeCartesianColumns (R q φ:ℝ) : Mat4 :=
  fun i j=>Fin.cases (if j=0 then 1 else 0)
    (fun a:Ix3=>Fin.cases 0 (fun k:Ix3=>Fin.cases (knActualPositiveLatSphere q φ a)
      (fun b:Fin 2=>Fin.cases (R*knActualPositiveLatVelocity q φ 1 0 a)
        (fun _=>R*knActualPositiveLatVelocity q φ 0 1 a) b) k) j) i

theorem kn_actual_positive_latitude_cartesian_frame_det_is_same_radius_square
    (R q φ:ℝ) (Q:q∈Ioo (-1:ℝ) 1) :
    (knActualLatitudeCartesianColumns R q φ).det=R^2 := by
  let J:=knActualLatitudeCartesianColumns R q φ
  let D:=J.submatrix Fin.succ Fin.succ
  let A:=knActualPositiveLatRadius q
  obtain ⟨Pos,S,_⟩:=kn_original_positive_latitude_radius_and_unit q φ Q
  have I:J.det=D.det:=by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single 0]
    · simp [D,knActualLatitudeCartesianColumns,J]
    · intro j _ h
      have E:J 0 j=0:=ite_eq_right h
      rw [E,mul_zero,zero_mul]
    · intro h
      exact (h (Finset.mem_univ 0)).elim
  rw [I,Matrix.det_fin_three]
  change (A*Real.cos φ)*(R*((-q/A)*Real.sin φ*1+A*Real.cos φ*0))*(R*(-0))-
      (A*Real.cos φ)*(R*((-q/A)*Real.sin φ*0+A*Real.cos φ*1))*(R*(-1))-
      (R*((-q/A)*Real.cos φ*1-A*Real.sin φ*0))*(A*Real.sin φ)*(R*(-0))+
      (R*((-q/A)*Real.cos φ*1-A*Real.sin φ*0))*(R*((-q/A)*Real.sin φ*0+A*Real.cos φ*1))*(-q)+
      (R*((-q/A)*Real.cos φ*0-A*Real.sin φ*1))*(A*Real.sin φ)*(R*(-1))-
      (R*((-q/A)*Real.cos φ*0-A*Real.sin φ*1))*(R*((-q/A)*Real.sin φ*1+A*Real.cos φ*0))*(-q)=_
  have A0:A≠0:=Pos.ne'
  field_simp [A0]
  have E:(Real.sin φ)^2=1-(Real.cos φ)^2:=by nlinarith only [Real.sin_sq_add_cos_sq φ]
  have U:A^2=1-q^2:=S
  ring_nf
  rw [E,show A^4=(A^2)^2 from by ring,U]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_positive_latitude_cartesian_frame_det_is_same_radius_square
