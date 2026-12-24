import TOD2_REALIZATION_ACTUAL_ANGULAR_CLOSED_FORM_RECTANGLE_STOKES_R10
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_ANGULAR_COULOMB_DENSITY_R10

/-! The angular chart is universal for a spacetime-valued homotopy of
the true end sphere. Its physical angular derivatives vanish on the
polar sides and coincide on the azimuth seam; the clock can vary over
the sphere. Thus the original rectangular Stokes theorem applies. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory ConverseGlue ChartCovariance StationaryRicci MPCenters
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
local notation "E" => SpaceTimeModel

def actualRecoveryAngularCylinderMap (r : ℝ) (z : E) : E :=
  z 3 • eAxis 0+actualSphereHomotopyWrittenMap (fun _=>0) (fun _=>r) z

theorem actual_recovery_angular_cylinder_smooth (r : ℝ) : ContDiff ℝ ∞ (actualRecoveryAngularCylinderMap r) :=
  ((axisRead 3).contDiff.smul_const (eAxis 0)).add
    (original_actual_angular_homotopy_is_smooth (fun _=>0) (fun _=>r) contDiff_const contDiff_const)

theorem actual_recovery_angular_cylinder_true_position (r θ φ s : ℝ) :
    actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ s)=
      s • eAxis 0+actualSphereHomotopySpatialInclusion (r • angularDirection θ φ) := by
  change s • eAxis 0+actualSphereHomotopySpatialInclusion (0+r • angularDirection θ φ)=_
  rw [zero_add]

theorem actual_recovery_angular_cylinder_three_true_columns (r θ φ s : ℝ) :
    let f := actualRecoveryAngularCylinderMap r
    let z := actualAngularParameters θ φ s
    fderiv ℝ f z (eAxis 1)=actualSphereHomotopySpatialInclusion (r • actualAngularThetaColumn θ φ) ∧
      fderiv ℝ f z (eAxis 2)=actualSphereHomotopySpatialInclusion (r • actualAngularPhiColumn θ φ) ∧
      fderiv ℝ f z (eAxis 3)=eAxis 0 := by
  intro f z
  let K := (axisRead 3).smulRight (eAxis 0)
  let G := actualSphereHomotopyWrittenMap (fun _=>0) (fun _=>r)
  have Dg := original_actual_angular_homotopy_is_smooth (fun _=>0) (fun _=>r) contDiff_const contDiff_const
  have D : fderiv ℝ f z=K+fderiv ℝ G z :=
    (K.hasFDerivAt.add (Dg.differentiable (by simp) z).hasFDerivAt).fderiv
  have H := original_actual_angular_homotopy_three_true_columns (fun _=>0) (fun _=>r) contDiff_const contDiff_const θ φ s
  have h1 : K (eAxis 1)=0 := by change (0:ℝ) • eAxis 0=0; exact zero_smul ℝ _
  have h2 : K (eAxis 2)=0 := by change (0:ℝ) • eAxis 0=0; exact zero_smul ℝ _
  have h3 : K (eAxis 3)=eAxis 0 := by change (1:ℝ) • eAxis 0=eAxis 0; exact one_smul ℝ _
  have G3 : fderiv ℝ G z (eAxis 3)=0 := by simpa only [deriv_const,zero_smul,add_zero,map_zero] using H.2.2
  rw [D,_root_.add_apply,_root_.add_apply,_root_.add_apply,h1,h2,h3,zero_add,zero_add,G3,add_zero]
  exact ⟨H.1,H.2.1,rfl⟩

theorem actual_recovery_angular_cylinder_stokes_for_actual_smooth_worldtube
    (r : ℝ) (G : E→E) (Gs : ∀ z,ContDiffAt ℝ ∞ G (actualRecoveryAngularCylinderMap r z))
    (B : Cov2) (Bs : ∀ i j,ContDiff ℝ ∞ (fun z=>B z i j)) (alt : ∀ z,(B z).transpose= -B z)
    (a b : ℝ) (ab : a≤b)
    (cl : ∀θ∈Icc (0:ℝ) Real.pi,∀φ∈Icc (0:ℝ) (2*Real.pi),∀s∈Icc a b,∀i j k,
      exteriorDerivative B (G (actualRecoveryAngularCylinderMap r (actualAngularParameters θ φ s))) i j k=0) :
    let f := G ∘ actualRecoveryAngularCylinderMap r
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ b) 1 2)=
      (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ a) 1 2) := by
  intro f
  let P := actualRecoveryAngularCylinderMap r
  have PS := actual_recovery_angular_cylinder_smooth r
  have F : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr (fun z=>(Gs z).comp z PS.contDiffAt)
  have D (z v : E) : fderiv ℝ f z v=fderiv ℝ G (P z) (fderiv ℝ P z v) := by
    change fderiv ℝ (G ∘ P) z v=_
    rw [fderiv_comp z ((Gs z).differentiableAt (by simp)) (PS.differentiable (by simp) z)]
    rfl
  have pc (θ φ s : ℝ) := actual_recovery_angular_cylinder_three_true_columns r θ φ s
  have hφ (φ : ℝ) : actualAngularPhiColumn Real.pi φ=0 ∧ actualAngularPhiColumn 0 φ=0 := by
    constructor <;> ext i <;> fin_cases i <;> simp [actualAngularPhiColumn]
  have seam (θ : ℝ) : angularDirection θ (2*Real.pi)=angularDirection θ 0 ∧
      actualAngularThetaColumn θ (2*Real.pi)=actualAngularThetaColumn θ 0 := by
    constructor <;> ext i <;> fin_cases i <;> simp [angularDirection,actualAngularThetaColumn,Real.sin_two_pi,Real.cos_two_pi]
  apply original_actual_closed_two_form_flux_same_at_homotopy_ends B f F Bs alt a b ab cl
  · intro φ s
    rw [mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F,
      mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F,
      D _ (eAxis 2),D (actualAngularParameters 0 φ s) (eAxis 2),
      (pc Real.pi φ s).2.1,(pc 0 φ s).2.1,(hφ φ).1,(hφ φ).2]
    simp
  · intro θ s
    let z := actualAngularParameters θ (2*Real.pi) s
    let w := actualAngularParameters θ 0 s
    have pos : P z=P w := by
      change actualRecoveryAngularCylinderMap r (actualAngularParameters θ (2*Real.pi) s)=
        actualRecoveryAngularCylinderMap r (actualAngularParameters θ 0 s)
      rw [actual_recovery_angular_cylinder_true_position,actual_recovery_angular_cylinder_true_position,(seam θ).1]
    have sp : f z=f w := congrArg G pos
    rw [mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F,
      mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ F]
    change chartB B (f z) (fderiv ℝ f z (eAxis 3)) (fderiv ℝ f z (eAxis 1))=
      chartB B (f w) (fderiv ℝ f w (eAxis 3)) (fderiv ℝ f w (eAxis 1))
    rw [sp,D z (eAxis 3),D z (eAxis 1),D w (eAxis 3),D w (eAxis 1),pos,
      (pc θ (2*Real.pi) s).2.2,(pc θ 0 s).2.2,(pc θ (2*Real.pi) s).1,(pc θ 0 s).1,(seam θ).2]

#print axioms actual_recovery_angular_cylinder_three_true_columns
#print axioms actual_recovery_angular_cylinder_stokes_for_actual_smooth_worldtube
end
end EMClassification.Tod3.Recovery
