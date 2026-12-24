import TOD2_REALIZATION_KN_PHYSICAL_SCALING_ELECTROVAC_R3
import integration_tod3.RestActualStationaryChartBook

/-! In true harmonic coordinates use x=M x' and t=M t', and scale the
underlying physical tensors by M⁻² and M⁻¹. Their actual pulls are
g(Mz') and M F(Mz'), not an independent re-normalized solution. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Matrix
open EMClassification.KNConverse
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000

def restActualMassCoordinateDilation (m : ℝ) : SpaceTimeModel→L[ℝ] SpaceTimeModel :=
  m • ContinuousLinearMap.id ℝ SpaceTimeModel

theorem rest_mass_actual_dilation_of_real_slice
    (m τ : ℝ) (m0 : m≠0) (x : SpaceModel) :
    restActualMassCoordinateDilation m (restTimeWrittenSlice (τ/m) x)=restTimeWrittenSlice τ (m • x) := by
  unfold restActualMassCoordinateDilation restTimeWrittenSlice
  rw [_root_.smul_apply,ContinuousLinearMap.id_apply,smul_add,smul_smul,map_smul]
  rw [show m*(τ/m)=τ by field_simp [m0]]

theorem rest_mass_actual_dilation_exact_Jacobian (m : ℝ) (z : SpaceTimeModel) :
    actualChartJacobian (restActualMassCoordinateDilation m) z=m • (1:Mat) := by
  let d := restActualMassCoordinateDilation m
  ext i j
  rw [actual_axis_jacobian d z d.differentiableAt]
  change (fderiv ℝ d z (eAxis j)) i=((m • (1:Mat)) i j)
  rw [d.fderiv,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  change m*(if i=j then (1:ℝ) else 0)=_
  rfl

theorem rest_mass_actual_dilation_pull_two_exact
    (m : ℝ) (g : Cov2) (z : SpaceTimeModel) :
    actualCoordinatePull (restActualMassCoordinateDilation m) g z=
      m^2 • g (restActualMassCoordinateDilation m z) := by
  unfold actualCoordinatePull
  rw [rest_mass_actual_dilation_exact_Jacobian,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,pow_two]

theorem rest_mass_actual_dilation_partial_exact
    (m : ℝ) (u : SpaceTimeModel→ℝ) (z : SpaceTimeModel) (i : Ix4)
    (hu : DifferentiableAt ℝ u (restActualMassCoordinateDilation m z)) :
    chartPartial (u ∘ restActualMassCoordinateDilation m) z i=
      m*chartPartial u (restActualMassCoordinateDilation m z) i := by
  let d := restActualMassCoordinateDilation m
  unfold chartPartial
  rw [(hu.hasFDerivAt.comp z d.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ u (d z) (m • eAxis i)=_
  rw [map_smul,smul_eq_mul]

def restActualMassUnitMetric (m : ℝ) (g : Cov2) : Cov2 := g ∘ restActualMassCoordinateDilation m

def restActualMassUnitMaxwell (m : ℝ) (F : Cov2) : Cov2 :=
  fun z=>m • F (restActualMassCoordinateDilation m z)

theorem rest_mass_actual_true_physical_unit_fields_are_same_EinsteinMaxwell
    (m : ℝ) (m0 : 0<m) (g F : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
    (fS : ∀ i j,ContDiffOn ℝ ∞ (fun z=>F z i j) O)
    (sym : ∀ y,(g y).transpose=g y)
    (alt : ∀ y∈O,(F y).transpose= -F y) (neg : ∀ y∈O,(g y).det<0)
    (E : ∀ y∈O,EinsteinMaxwellAt g F y) :
    ∀ z∈(restActualMassCoordinateDilation m) ⁻¹' O,
      EinsteinMaxwellAt (restActualMassUnitMetric m g) (restActualMassUnitMaxwell m F) z := by
  let k := m⁻¹
  let d := restActualMassCoordinateDilation m
  let G := knScaleWrittenTensor (k^2) g
  let B := knScaleWrittenTensor k F
  let V := d ⁻¹' O
  have k0 : 0<k := inv_pos.mpr m0
  have Vo : IsOpen V := Oo.preimage d.continuous
  have Gsmooth (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>G z i j) O :=
    contDiffOn_const.mul (gS i j)
  have Bsmooth (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>B z i j) O :=
    contDiffOn_const.mul (fS i j)
  have Gsym (y : SpaceTimeModel) : (G y).transpose=G y := by
    change (k^2 • g y).transpose=k^2 • g y
    rw [Matrix.transpose_smul,sym]
  have Balt (y : SpaceTimeModel) (hy : y∈O) : (B y).transpose= -B y := by
    change (k • F y).transpose= -(k • F y)
    rw [Matrix.transpose_smul,alt y hy,smul_neg]
  have Gneg (y : SpaceTimeModel) (hy : y∈O) : (G y).det<0 := by
    change (k^2 • g y).det<0
    rw [Matrix.det_smul,Fintype.card_fin]
    exact mul_neg_of_pos_of_neg (by positivity) (neg y hy)
  have dpos (y : SpaceTimeModel) (_ : y∈V) : 0<(actualChartJacobian d y).det := by
    rw [rest_mass_actual_dilation_exact_Jacobian,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
    positivity
  have Gid : actualCoordinatePull d G=restActualMassUnitMetric m g := by
    funext y
    rw [rest_mass_actual_dilation_pull_two_exact]
    change m^2 • (k^2 • g (d y))=g (d y)
    rw [smul_smul,show m^2*k^2=1 by unfold k; field_simp [m0.ne'],one_smul]
  have Bid : actualCoordinatePull d B=restActualMassUnitMaxwell m F := by
    funext y
    rw [rest_mass_actual_dilation_pull_two_exact]
    change m^2 • (k • F (d y))=m • F (d y)
    rw [smul_smul,show m^2*k=m by unfold k; field_simp [m0.ne']]
  rw [←Gid,←Bid]
  exact actual_EinsteinMaxwell_pull_written_chart G B d V O Vo Oo
    d.contDiff.contDiffOn (fun _ hx=>hx) dpos Gsmooth Bsmooth Gsym Balt Gneg
    (fun y hy=>kn_actual_EinsteinMaxwell_preserved_by_physical_scale g F O Oo gS fS neg E k k0 y hy)

#print axioms rest_mass_actual_dilation_of_real_slice
#print axioms rest_mass_actual_dilation_exact_Jacobian
#print axioms rest_mass_actual_dilation_pull_two_exact
#print axioms rest_mass_actual_dilation_partial_exact
#print axioms rest_mass_actual_true_physical_unit_fields_are_same_EinsteinMaxwell
end
end EMClassification.Tod3.RestHarmonic
