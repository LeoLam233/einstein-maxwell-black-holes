
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_Q_CANONICAL_PRODUCT_MAP_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SHIFTED_FOUR_CARTESIAN_CHART_R3
import TOD2_REALIZATION_KN_ACTUAL_POSITIVE_LATITUDE_CARTESIAN_ORIENTATION_R2
import TOD2_REALIZATION_ACTUAL_ANGULAR_HOMOTOPY_TRUE_WRITTEN_MAP_R8
import TOD2_REALIZATION_ACTUAL_PHYSICAL_EQUIVALENT_REGULAR_SOURCE_CHART

/-! The orientation matrix is the first derivative of the true
Q-to-Cartesian transition, including the original stationary time
and the same radial shift. -/
namespace EMClassification.KNConverse
open Set Function Matrix Filter ConverseGlue MPCenters EMClassification.Tod3.ChartCovariance
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000
local notation "E" => SpaceTimeModel
local notation "Mat4" => Matrix Ix4 Ix4 ℝ

def knActualQToShiftedCartesian (P:Parameters) (z:E) : E :=
  (axisRead 0 z) • eAxis 0+
  actualSphereHomotopySpatialInclusion ((axisRead 1 z-P.M) •
    (WithLp.toLp 2 (knActualPositiveLatSphere (axisRead 2 z) (axisRead 3 z))))

theorem kn_actual_q_to_shifted_cartesian_same_write (P:Parameters)
    (z:knActualNativeQRoom (knExteriorOpenRadial P)) :
    (knActualCartesianWrite P (knActualNativeQProductMap (knExteriorOpenRadial P) z)).val=
      knActualQToShiftedCartesian P z.val := by
  let w:SpaceModel:=(axisRead 1 z.val-P.M) • WithLp.toLp 2
    (knActualPositiveLatSphere (axisRead 2 z.val) (axisRead 3 z.val))
  change actualMPAssembleCartesian (axisRead 0 z.val,WithLp.ofLp w)=
    axisRead 0 z.val • eAxis 0+actualSphereHomotopySpatialInclusion w
  have H:=actual_mp_assemble_cartesian_reads_both_true_coordinates (axisRead 0 z.val,WithLp.ofLp w)
  ext i
  refine Fin.cases ?_ (fun a=>?_) i
  · change axisRead 0 (actualMPAssembleCartesian (axisRead 0 z.val,WithLp.ofLp w))=axisRead 0 z.val*1+0
    rw [H.1]
    ring
  · change normMPNativeSpatialProjection (actualMPAssembleCartesian (axisRead 0 z.val,WithLp.ofLp w)) a=
      axisRead 0 z.val*0+w a
    rw [H.2]
    ring

theorem kn_actual_Q_Cartesian_transition_smooth_at_original_nonpole
    (P:Parameters) (z:E) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) :
    ContDiffAt ℝ ∞ (knActualQToShiftedCartesian P) z := by
  let q:=axisRead 2 z
  have T:0<1-q^2:=by
    have B:=mul_pos (sub_pos.mpr Q.2) (by linarith only [Q.1] : 0<1+axisRead 2 z)
    nlinarith only [B]
  have s (i:Ix4):ContDiffAt ℝ ∞ (axisRead i) z:=(axisRead i).contDiff.contDiffAt
  have c : ContDiffAt ℝ ∞ (fun w=>knActualPositiveLatRadius (axisRead 2 w)) z:=
    (contDiffAt_const.sub ((s 2).pow 2)).sqrt T.ne'
  let V:Spatial≃L[ℝ]SpaceModel:=(WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv
  have n : ContDiffAt ℝ ∞ (fun w=>WithLp.toLp 2 (knActualPositiveLatSphere (axisRead 2 w) (axisRead 3 w))) z:=by
    apply V.contDiff.contDiffAt.comp z
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact c.mul (Real.contDiff_cos.contDiffAt.comp z (s 3))
    · exact c.mul (Real.contDiff_sin.contDiffAt.comp z (s 3))
    · exact (s 2).neg
  exact ((s 0).smul contDiffAt_const).add
    (actualSphereHomotopySpatialInclusion.contDiff.contDiffAt.comp z (((s 1).sub contDiffAt_const).smul n))

theorem kn_actual_same_Q_to_Cartesian_derivative_has_positive_det
    (P:Parameters) (z:E) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1) (R:P.M<axisRead 1 z) :
    actualChartJacobian (knActualQToShiftedCartesian P) z=
      knActualLatitudeCartesianColumns (axisRead 1 z-P.M) (axisRead 2 z) (axisRead 3 z) ∧
    0<(actualChartJacobian (knActualQToShiftedCartesian P) z).det := by
  let f:=knActualQToShiftedCartesian P
  let ρ:=axisRead 1 z-P.M
  let q:=axisRead 2 z
  let φ:=axisRead 3 z
  let K:=knActualLatitudeCartesianColumns ρ q φ
  have A : actualChartJacobian f z=K:=by
    ext i j
    let u:=eAxis j
    let b:=fun t:ℝ=>z+t • u
    have Db:HasDerivAt b u 0:=by
      simpa only [b,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
    have B₀:z=b 0:=by simp [b]
    have DbF:HasDerivAt (fun t=>f (b t)) (fderiv ℝ f z u) 0:=
      ((kn_actual_Q_Cartesian_transition_smooth_at_original_nonpole P z Q).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 Db B₀
    have D (k:Ix4):HasDerivAt (fun t=>axisRead k (b t)) (axisRead k u) 0:=
      (axisRead k).hasFDerivAt.comp_hasDerivAt 0 Db
    have N (a:Ix3):HasDerivAt (fun t=>knActualPositiveLatSphere
        (axisRead 2 (b t)) (axisRead 3 (b t)) a)
      (knActualPositiveLatVelocity q φ (axisRead 2 u) (axisRead 3 u) a) 0:=by
      have C (k:Ix4)(t:ℝ):axisRead k (b t)=axisRead k z+t*axisRead k u:=by simp [b,smul_eq_mul]
      simp_rw [C]
      exact kn_actual_positive_latitude_slots_have_true_first_derivatives q φ (axisRead 2 u) (axisRead 3 u) Q a
    have F (k:Ix4):HasDerivAt (fun t=>axisRead k (f (b t))) (axisRead k (fderiv ℝ f z u)) 0:=
      (axisRead k).hasFDerivAt.comp_hasDerivAt 0 DbF
    rw [actual_axis_jacobian f z ((kn_actual_Q_Cartesian_transition_smooth_at_original_nonpole P z Q).differentiableAt (by simp))]
    refine Fin.cases ?_ (fun a=>?_) i
    · have d : (fun t=>axisRead 0 (f (b t)))=fun t=>axisRead 0 (b t):=by
        funext t
        change axisRead 0 (b t)*1+0=_
        ring
      have F₀:=F 0
      rw [d] at F₀
      change axisRead 0 (fderiv ℝ f z u)=_
      rw [F₀.unique (D 0)]
      change axisRead 0 (eAxis j)=(if j=0 then 1 else 0)
      simp [axisRead,eAxis,eq_comm]
    · have d : (fun t=>axisRead a.succ (f (b t)))=fun t=>(axisRead 1 (b t)-P.M)*
          knActualPositiveLatSphere (axisRead 2 (b t)) (axisRead 3 (b t)) a:=by
        funext t
        change axisRead 0 (b t)*0+(axisRead 1 (b t)-P.M)*
          knActualPositiveLatSphere (axisRead 2 (b t)) (axisRead 3 (b t)) a=_
        rw [mul_zero,zero_add]
      have Fa:=F a.succ
      rw [d] at Fa
      have U:=Fa.unique (((D 1).sub_const P.M).mul (N a))
      change axisRead a.succ (fderiv ℝ f z u)=_
      rw [U,←B₀]
      change axisRead 1 u*knActualPositiveLatSphere q φ a+
        ρ*knActualPositiveLatVelocity q φ (axisRead 2 u) (axisRead 3 u) a=_
      have K0 : K a.succ 0=0:=rfl
      have K1 : K a.succ 1=knActualPositiveLatSphere q φ a:=rfl
      have K2 : K a.succ 2=ρ*knActualPositiveLatVelocity q φ 1 0 a:=rfl
      have K3 : K a.succ 3=ρ*knActualPositiveLatVelocity q φ 0 1 a:=rfl
      fin_cases j
      · change axisRead 1 (eAxis 0)*_+ρ*knActualPositiveLatVelocity q φ
          (axisRead 2 (eAxis 0)) (axisRead 3 (eAxis 0)) a=K a.succ 0
        rw [K0]
        fin_cases a <;> norm_num [axisRead,eAxis,knActualPositiveLatVelocity]
      · change axisRead 1 (eAxis 1)*_+ρ*knActualPositiveLatVelocity q φ
          (axisRead 2 (eAxis 1)) (axisRead 3 (eAxis 1)) a=K a.succ 1
        rw [K1]
        fin_cases a <;> norm_num [axisRead,eAxis,knActualPositiveLatVelocity]
      · change axisRead 1 (eAxis 2)*_+ρ*knActualPositiveLatVelocity q φ
          (axisRead 2 (eAxis 2)) (axisRead 3 (eAxis 2)) a=K a.succ 2
        rw [K2]
        simp [axisRead,eAxis]
      · change axisRead 1 (eAxis 3)*_+ρ*knActualPositiveLatVelocity q φ
          (axisRead 2 (eAxis 3)) (axisRead 3 (eAxis 3)) a=K a.succ 3
        rw [K3]
        simp [axisRead,eAxis]
  refine ⟨A,?_⟩
  rw [A,kn_actual_positive_latitude_cartesian_frame_det_is_same_radius_square ρ q φ Q]
  exact sq_pos_of_pos (sub_pos.mpr R)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_q_to_shifted_cartesian_same_write
#print axioms EMClassification.KNConverse.kn_actual_Q_Cartesian_transition_smooth_at_original_nonpole
#print axioms EMClassification.KNConverse.kn_actual_same_Q_to_Cartesian_derivative_has_positive_det
