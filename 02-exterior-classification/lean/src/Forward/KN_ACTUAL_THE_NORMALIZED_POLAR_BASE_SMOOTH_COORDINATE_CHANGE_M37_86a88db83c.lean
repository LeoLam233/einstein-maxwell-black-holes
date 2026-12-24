import TOD2_FORWARD_KN_ACTUAL_TRUE_ORIGINAL_ROUND_INVERSE_METRIC_AND_COMPLEX_FIELD_CLOSE_EVERY_NATIVE_END_AND_THE_WHOLE_PUBLISHED_CLASSIFICATION_M31

/-! The basepoint AND tangent are changed together. Differential
equations in the dimensionless true polar chart must not be
differentiated in the dimensionful native latitude coordinates. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Inverse KNConverse Tod4
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "E" => SpaceTimeModel

def knActualUnitPolarToNativeQ (m:ℝ) (y:E):E:=
  ∑i:Ix4, (![m*axisRead 0 y,m*axisRead 1 y,-Real.cos (axisRead 2 y),axisRead 3 y]:Ix4→ℝ) i • eAxis i

def knActualNativeQToUnitPolar (m:ℝ) (z:E):E:=
  WithLp.toLp 2 ![axisRead 0 z/m,axisRead 1 z/m,Real.arccos (-(axisRead 2 z)),axisRead 3 z]

theorem kn_actual_dimensionless_polar_chart_read (m:ℝ) (y:E):
    knActualUnitPolarToNativeQ m y=WithLp.toLp 2 ![m*axisRead 0 y,m*axisRead 1 y,-Real.cos (axisRead 2 y),axisRead 3 y] :=
  sum_smul_eAxis (WithLp.toLp 2 (![m*axisRead 0 y,m*axisRead 1 y,-Real.cos (axisRead 2 y),axisRead 3 y]:Ix4→ℝ))

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_dimensionless_polar_chart_and_azimuth_are_smooth_and_have_the_exact_true_tangent
    (m:ℝ) (y v:E) :
    ContDiff ℝ ∞ (knActualUnitPolarToNativeQ m) ∧
    fderiv ℝ (knActualUnitPolarToNativeQ m) y v=
      knActualNativeLatitudeVelocityFromUnitPolar m (Real.sin (axisRead 2 y)) v.ofLp := by
  let f:=fun (i:Ix4) (x:E)=>(![m*axisRead 0 x,m*axisRead 1 x,-Real.cos (axisRead 2 x),axisRead 3 x]:Ix4→ℝ) i
  let J:Ix4→(E→L[ℝ]ℝ):=![m • axisRead 0,m • axisRead 1,Real.sin (axisRead 2 y) • axisRead 2,axisRead 3]
  have D (i:Ix4):HasFDerivAt (f i) (J i) y:=by
    fin_cases i
    · exact (axisRead 0).hasFDerivAt.const_smul m
    · exact (axisRead 1).hasFDerivAt.const_smul m
    · have H:=((Real.hasDerivAt_cos (axisRead 2 y)).comp_hasFDerivAt y (axisRead 2).hasFDerivAt).neg
      change HasFDerivAt (fun x:E=> -Real.cos (axisRead 2 x)) (Real.sin (axisRead 2 y) • axisRead 2) y
      change HasFDerivAt (fun x:E=>-Real.cos (axisRead 2 x)) (-((-Real.sin (axisRead 2 y)) • axisRead 2)) y at H
      have eq: -((-Real.sin (axisRead 2 y)) • axisRead 2)=Real.sin (axisRead 2 y) • axisRead 2:=by
        ext v
        change -((-Real.sin (axisRead 2 y))*(axisRead 2 v))=Real.sin (axisRead 2 y)*(axisRead 2 v)
        ring
      rw [eq] at H
      exact H
    · exact (axisRead 3).hasFDerivAt
  have tot:HasFDerivAt (knActualUnitPolarToNativeQ m) (∑i:Ix4,(J i).smulRight (eAxis i)) y:=
    HasFDerivAt.fun_sum (fun i (_:i∈Finset.univ)=>(D i).smul_const (eAxis i))
  constructor
  · change ContDiff ℝ ∞ (fun x:E=>∑i:Ix4,f i x • eAxis i)
    have cf (i:Ix4):ContDiff ℝ ∞ (f i):=by
      fin_cases i
      · change ContDiff ℝ ∞ (fun x:E=>m*axisRead 0 x)
        fun_prop
      · change ContDiff ℝ ∞ (fun x:E=>m*axisRead 1 x)
        fun_prop
      · change ContDiff ℝ ∞ (fun x:E=>-Real.cos (axisRead 2 x))
        fun_prop
      · exact (axisRead 3).contDiff
    fun_prop
  · rw [tot.fderiv]
    simp only [_root_.sum_apply,ContinuousLinearMap.smulRight_apply]
    rw [←sum_smul_eAxis (knActualNativeLatitudeVelocityFromUnitPolar m (Real.sin (axisRead 2 y)) v.ofLp)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    fin_cases i <;> rfl

theorem kn_actual_true_dimensionless_polar_chart_reaches_each_native_nonpolar_point_with_its_original_jacobian
    (m:ℝ) (mp:0<m) (z:E) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) :
    let y:=knActualNativeQToUnitPolar m z
    knActualUnitPolarToNativeQ m y=z ∧
      ∀v:E,fderiv ℝ (knActualUnitPolarToNativeQ m) y v=
        knActualNativeLatitudeVelocityFromUnitPolar m (knActualPositiveLatRadius (axisRead 2 z)) v.ofLp := by
  intro y
  have cosθ:Real.cos (Real.arccos (-(axisRead 2 z)))= -(axisRead 2 z):=
    Real.cos_arccos (by linarith only [Q.2]) (by linarith only [Q.1])
  have sinθ:Real.sin (Real.arccos (-(axisRead 2 z)))=knActualPositiveLatRadius (axisRead 2 z):=by
    change _=Real.sqrt (1-(axisRead 2 z)^2)
    rw [Real.sin_arccos,neg_sq]
  constructor
  · rw [kn_actual_dimensionless_polar_chart_read]
    apply PiLp.ext
    intro i
    fin_cases i
    · change m*((axisRead 0 z)/m)=axisRead 0 z
      field_simp
    · change m*((axisRead 1 z)/m)=axisRead 1 z
      field_simp
    · change -Real.cos (Real.arccos (-(axisRead 2 z)))=axisRead 2 z
      rw [cosθ,neg_neg]
    · rfl
  · intro v
    exact (kn_actual_dimensionless_polar_chart_and_azimuth_are_smooth_and_have_the_exact_true_tangent m y v).2.trans
      (congrArg (fun s=>knActualNativeLatitudeVelocityFromUnitPolar m s v.ofLp) sinθ)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_true_dimensionless_polar_chart_reaches_each_native_nonpolar_point_with_its_original_jacobian
