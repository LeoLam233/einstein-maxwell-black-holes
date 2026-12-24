import TOD2_NORM_ACTUAL_NORMAL_FRAME_UNIFORM_SLOT_PRICE_R4
import TOD2_NORM_ACTUAL_HELICITY_PULLS_BACK_TO_GRAPH_ROW_R3

/-! The same actual electric and magnetic field values
pay both normal-frame helicity slots and the vertical
potential derivative. There is no extra requirement on
derivatives of F, nor on a separate observer. -/
namespace EMClassification
open Matrix Tod4 RadialLiftIVP
open scoped Matrix BigOperators ContDiff ComplexConjugate
noncomputable section
set_option maxRecDepth 4760
set_option maxHeartbeats 4200000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder

theorem norm_actual_complex_PhysicalPair_point_price
    (F B:FourMatrix) (i j:Ix4) :
    ‖complexPhysicalPair F B i j‖≤|F i j|+|B i j| := by
  unfold complexPhysicalPair
  have q := norm_add_le (F i j:ℂ) (Complex.I*(B i j:ℂ))
  simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using q

theorem norm_actual_vertical_Maxwell_complex_slot_price
    (F B:FourMatrix) (Z:ℝ) (v:NormPlane→ℝ) (x:U)
    (vr:DifferentiableAt ℝ v x.2) :
    ‖normActualPhysicalMaxwellComplexCovector F B
      (fderiv ℝ (normPhysicalUnscaledTransverseCollar Z v) x (1,0))‖≤
      |F 0 3|+|B 0 3| := by
  have r := norm_actual_physical_w_and_horizontal_axes Z v x vr 0 1
  have e : fderiv ℝ (normPhysicalUnscaledTransverseCollar Z v) x ((1,0):U)=endUnitAxis 2 :=
    r.trans (by simp [normOriginalPlanarPhysicalPoint])
  rw [e]
  have eAxis₂ : endUnitAxis (2:Ix3)=WithLp.toLp 2 (Pi.single (2:Ix3) (1:ℝ)) := by
    ext j
    fin_cases j <;> norm_num [endUnitAxis,Pi.single_apply]
  rw [eAxis₂,norm_actual_physical_complex_covector_axis_slots]
  simpa [Pi.single_apply,Fin.sum_univ_succ] using norm_actual_complex_PhysicalPair_point_price F B 0 3

theorem norm_actual_normal_helicity_from_native_slot_cost
    (F B A:FourMatrix) (Y W:ℝ) (y0:0≤Y) (w0:0≤W)
    (f:∀i j,|F i j|≤W) (d:∀i j,|B i j|≤W)
    (a:∀i j,|A i j|≤Y) (j:Ix4) :
    ‖complexPhysicalPair (Aᵀ*F*A) (Aᵀ*B*A) 0 j‖≤32*Y^2*W := by
  have q := norm_actual_complex_PhysicalPair_point_price (Aᵀ*F*A) (Aᵀ*B*A) 0 j
  have r := norm_stationary_normal_FourMatrix_transform_price F A W Y w0 y0 f a 0 j
  have s := norm_stationary_normal_FourMatrix_transform_price B A W Y w0 y0 d a 0 j
  nlinarith only [q,r,s]

end
end EMClassification
#print axioms EMClassification.norm_actual_complex_PhysicalPair_point_price
#print axioms EMClassification.norm_actual_vertical_Maxwell_complex_slot_price
#print axioms EMClassification.norm_actual_normal_helicity_from_native_slot_cost
