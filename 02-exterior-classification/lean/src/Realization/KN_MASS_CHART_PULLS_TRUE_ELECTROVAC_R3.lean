import TOD2_REALIZATION_KN_TRUE_PHYSICAL_MASS_CHART_R2

/-! Use the already checked covariances in the order of the original
model: genuine constant scale of the same g/F, then the oriented
mass-units coordinate change. The output has the physical KN metric
with its original mass/radius, not an abstract transformed metric. -/
namespace EMClassification.KNConverse
open Set Function
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def knPhysicalFfromUnit (M:ℝ) (F:Cov2) : Cov2 :=
  actualCoordinatePull (knMassUnitsChart M) (knScaleWrittenTensor M F)

theorem kn_true_physical_mass_model_electrovac
    (P:Parameters) (F:Cov2)
    (Fs:∀ i j,ContDiffOn ℝ ∞ (fun x=>F x i j)
      (actualKNPositiveOrientationBox (outer (knUnitMassParams P))))
    (Fa:∀ z∈actualKNPositiveOrientationBox (outer (knUnitMassParams P)),(F z).transpose= -F z)
    (E:∀ z∈actualKNPositiveOrientationBox (outer (knUnitMassParams P)),
      EinsteinMaxwellAt (actualKNWrittenMetric (knUnitMassParams P)) F z)
    (x:SpaceTimeModel) (hx:x∈actualKNPositiveOrientationBox (outer P)) :
    EinsteinMaxwellAt (actualKNWrittenMetric P) (knPhysicalFfromUnit P.M F) x := by
  let Q := knUnitMassParams P
  let g := actualKNWrittenMetric Q
  let G := knScaleWrittenTensor (P.M^2) g
  let B := knScaleWrittenTensor P.M F
  let O := actualKNPositiveOrientationBox (outer Q)
  let V := actualKNPositiveOrientationBox (outer P)
  have Oo : IsOpen O := (kn_off_axis_actual_box_open_and_convex (outer Q)).1
  have Vo : IsOpen V := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have gs := kn_offshell_actual_written_metric_smooth Q
  have gn (z:SpaceTimeModel) (hz:z∈O) : (g z).det<0 :=
    (kn_offshell_actual_written_metric_lorentz Q z hz).1
  have Scaled : ∀ z∈O,EinsteinMaxwellAt G B z :=
    kn_actual_EinsteinMaxwell_preserved_by_physical_scale g F O Oo gs Fs gn E P.M P.mass_pos
  have Gs (i j:Ix4) : ContDiffOn ℝ ∞ (fun x=>G x i j) O :=
    contDiffOn_const.mul (gs i j)
  have Bs (i j:Ix4) : ContDiffOn ℝ ∞ (fun x=>B x i j) O :=
    contDiffOn_const.mul (Fs i j)
  have Gsym (z:SpaceTimeModel) : (G z).transpose=G z := by
    change ((P.M^2) • g z).transpose=(P.M^2) • g z
    rw [Matrix.transpose_smul,kn_offshell_actual_written_metric_symm]
  have Balt (z:SpaceTimeModel) (hz:z∈O) : (B z).transpose= -B z := by
    change (P.M • F z).transpose= -(P.M • F z)
    rw [Matrix.transpose_smul,Fa z hz,smul_neg]
  have Gneg (z:SpaceTimeModel) (hz:z∈O) : (G z).det<0 := by
    change ((P.M^2) • g z).det<0
    rw [Matrix.det_smul]
    exact mul_neg_of_pos_of_neg (pow_pos (pow_pos P.mass_pos 2) _) (gn z hz)
  have R := actual_EinsteinMaxwell_pull_written_chart G B (knMassUnitsChart P.M) V O
    Vo Oo (knMassUnitsChart P.M).contDiff.contDiffOn (kn_mass_units_actual_oriented_exterior P)
    (fun y _=>kn_mass_units_actual_jacobian_positive P.M P.mass_pos y)
    Gs Bs Gsym Balt Gneg Scaled x hx
  change EinsteinMaxwellAt (actualCoordinatePull (knMassUnitsChart P.M)
      (knScaleWrittenTensor (P.M^2) (actualKNWrittenMetric (knUnitMassParams P))))
      (knPhysicalFfromUnit P.M F) x at R
  rwa [kn_mass_units_pullback_is_same_original_metric P] at R

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_true_physical_mass_model_electrovac
