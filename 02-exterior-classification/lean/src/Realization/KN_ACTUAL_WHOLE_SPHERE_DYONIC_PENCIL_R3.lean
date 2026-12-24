import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_BUNDLED_METRIC_R2

/-! The two independently signed, globally smooth native KN rows.
Writing the magnetic part as d((a n₃/Σ)η) plus the true sphere
area form avoids a singular monopole potential at either axis. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
local notation "E" => KNModelVelocity

def knNativeWedge (u v:E→L[ℝ]ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  u.smulRight v-v.smulRight u

def knNativeSphereArea (n:Fin 3→ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  n 0 • knNativeWedge (knActualVelocitySphere 1) (knActualVelocitySphere 2)+
  n 1 • knNativeWedge (knActualVelocitySphere 2) (knActualVelocitySphere 0)+
  n 2 • knNativeWedge (knActualVelocitySphere 0) (knActualVelocitySphere 1)

def knNativeSigma (a r x:ℝ) : ℝ := r^2+a^2*x^2

def knNativeEtaExteriorDerivative (a:ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  (-2*a) • knNativeWedge (knActualVelocitySphere 0) (knActualVelocitySphere 1)

def knNativeElectricWeightDerivative (a r x:ℝ) : E→L[ℝ]ℝ :=
  ((r^2-a^2*x^2)/(knNativeSigma a r x)^2) • knActualVelocityRadius+
  ((2*r*a^2*x)/(knNativeSigma a r x)^2) • knActualVelocitySphere 2

def knNativeMagneticWeightDerivative (a r x:ℝ) : E→L[ℝ]ℝ :=
  ((-2*a*x*r)/(knNativeSigma a r x)^2) • knActualVelocityRadius+
  (a*(r^2-a^2*x^2)/(knNativeSigma a r x)^2) • knActualVelocitySphere 2

def knNativeElectricPencil (a r:ℝ) (n:Fin 3→ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  knNativeWedge (knNativeElectricWeightDerivative a r (n 2)) (knActualVelocityEta a n)+
    (-r/knNativeSigma a r (n 2)) • knNativeEtaExteriorDerivative a

def knNativeMagneticPencil (a r:ℝ) (n:Fin 3→ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  knNativeWedge (knNativeMagneticWeightDerivative a r (n 2)) (knActualVelocityEta a n)+
    (a*n 2/knNativeSigma a r (n 2)) • knNativeEtaExteriorDerivative a+
    knNativeSphereArea n

def knNativeDyonicPencil (a r Qe Qm:ℝ) (n:Fin 3→ℝ) : E→L[ℝ]E→L[ℝ]ℝ :=
  Qe • knNativeElectricPencil a r n+Qm • knNativeMagneticPencil a r n

theorem kn_same_native_wedge_true_evaluation (L K:E→L[ℝ]ℝ) (u v:E) :
    knNativeWedge L K u v=L u*K v-L v*K u := by
  simp [knNativeWedge,smul_eq_mul,mul_comm]

theorem kn_native_real_electric_and_magnetic_pencil_is_alternating
    (a r Qe Qm:ℝ) (n:Fin 3→ℝ) (u:E) :
    knNativeElectricPencil a r n u u=0∧knNativeMagneticPencil a r n u u=0∧
    knNativeDyonicPencil a r Qe Qm n u u=0 := by
  simp [knNativeDyonicPencil,knNativeElectricPencil,knNativeMagneticPencil,
    knNativeEtaExteriorDerivative,knNativeSphereArea,kn_same_native_wedge_true_evaluation]

theorem kn_native_true_weights_have_their_displayed_derivatives
    (a r x:ℝ) (h:knNativeSigma a r x≠0) :
    HasFDerivAt (fun y:ℝ×ℝ=> -y.1/knNativeSigma a y.1 y.2)
      (((r^2-a^2*x^2)/(knNativeSigma a r x)^2) • ContinuousLinearMap.fst ℝ ℝ ℝ+
        ((2*r*a^2*x)/(knNativeSigma a r x)^2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r,x) ∧
    HasFDerivAt (fun y:ℝ×ℝ=> (a*y.2)/knNativeSigma a y.1 y.2)
      (((-2*a*x*r)/(knNativeSigma a r x)^2) • ContinuousLinearMap.fst ℝ ℝ ℝ+
        ((a*(r^2-a^2*x^2))/(knNativeSigma a r x)^2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r,x) := by
  let X:=(r,x)
  let R:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let C:=ContinuousLinearMap.snd ℝ ℝ ℝ
  have rD : HasFDerivAt (fun y:ℝ×ℝ=>y.1) R X := R.hasFDerivAt
  have xD : HasFDerivAt (fun y:ℝ×ℝ=>y.2) C X := C.hasFDerivAt
  have den := ((rD.pow 2).add ((xD.pow 2).const_mul (a^2)))
  change HasFDerivAt (fun y:ℝ×ℝ=>knNativeSigma a y.1 y.2) _ X at den
  have inv := (hasDerivAt_inv h).comp_hasFDerivAt X den
  have hE := rD.neg.mul inv
  have M := (xD.const_mul a).mul inv
  constructor
  · rw [show (fun y:ℝ×ℝ=> -y.1/knNativeSigma a y.1 y.2)=
        (fun y=> -y.1*(knNativeSigma a y.1 y.2)⁻¹) from funext fun _=>div_eq_mul_inv _ _]
    apply hE.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    simp [X,R,C,knNativeSigma,smul_eq_mul]
    have hn : r^2+a^2*x^2≠0 := h
    field_simp [hn]
    ring
  · rw [show (fun y:ℝ×ℝ=> (a*y.2)/knNativeSigma a y.1 y.2)=
        (fun y=> (a*y.2)*(knNativeSigma a y.1 y.2)⁻¹) from funext fun _=>div_eq_mul_inv _ _]
    apply M.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    simp [X,R,C,knNativeSigma,smul_eq_mul]
    have hn : r^2+a^2*x^2≠0 := h
    field_simp [hn]
    ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_same_native_wedge_true_evaluation
#print axioms EMClassification.KNConverse.kn_native_real_electric_and_magnetic_pencil_is_alternating
#print axioms EMClassification.KNConverse.kn_native_true_weights_have_their_displayed_derivatives
