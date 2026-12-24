import TOD2_REALIZATION_KN_MASS_SCALE_ACTUAL_PENCIL_R7
import TOD2_REALIZATION_KN_MASS_CHART_PULLS_TRUE_ELECTROVAC_R3
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_PENCIL_REGULAR_AND_EQUATIONS_R6

/-! Exact true Faraday mass pullback and arbitrary physical M>0
readback. Uses the same original unit-mass fields at the same
germ; this is stronger than solving the equation for some F. -/
namespace EMClassification.KNConverse
open Set Filter
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_mass_pull_true_tensor_slots (M:ℝ) (F:Cov2) (y:SpaceTimeModel) (i j:KIx) :
    knPhysicalFfromUnit M F y i j=
      knMassPullWeight M i*knMassPullWeight M j*M*F (knMassUnitsChart M y) i j := by
  unfold knPhysicalFfromUnit actualCoordinatePull knScaleWrittenTensor
  rw [kn_mass_units_actual_jacobian]
  unfold knPhysicalMassScaleJacobian
  rw [Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have W (i:KIx) : (![M⁻¹,M⁻¹,1,1] : KIx→ℝ) i=knMassPullWeight M i := by
    fin_cases i <;> simp [knMassPullWeight]
  rw [W,W]
  change knMassPullWeight M i*(M*F (knMassUnitsChart M y) i j)*knMassPullWeight M j=_
  ring

theorem kn_original_positive_chart_pencil_as_formula
    (a:ℝ) (y:SpaceTimeModel) (r:0<axisRead 1 y) (i j:KIx) :
    actualKNWrittenPencil a y i j=knMassOrientedPencil (axisRead 1 y) a (-axisRead 2 y) Complex.I i j := by
  unfold knMassOrientedPencil
  rw [kn_actual_positive_chart_pencil_read_exact a y r i j,kn_actual_written_positive_oriented_U_read]

theorem kn_mass_pull_is_same_actual_electric_Faraday
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    knPhysicalFfromUnit P.M (readRealTwo (actualKNWrittenEM (knUnitMassParams P))) y=
      readRealTwo (actualKNWrittenEM P) y := by
  let M := P.M
  let Q := knUnitMassParams P
  let u := knMassUnitsChart M y
  let r := axisRead 1 y
  let x := -axisRead 2 y
  have hU : u∈actualKNPositiveOrientationBox (outer Q) := kn_mass_units_actual_oriented_exterior P hy
  have rp : 0<r := (kn_offshell_actual_written_exterior_positivity P y hy).1
  have ru : 0<axisRead 1 u := (kn_offshell_actual_written_exterior_positivity Q u hU).1
  have R : axisRead 1 u=r/M := by
    unfold u r
    rw [kn_mass_units_actual_axis_read]
    simp [div_eq_mul_inv,mul_comm]
  have X : -axisRead 2 u=x := by
    unfold u x
    rw [kn_mass_units_actual_axis_read]
    simp
  ext i j
  rw [kn_mass_pull_true_tensor_slots]
  change knMassPullWeight M i*knMassPullWeight M j*M*
      ((Q.charge:ℂ)*actualKNWrittenPencil Q.spin u i j).re=
      ((P.charge:ℂ)*actualKNWrittenPencil P.spin y i j).re
  rw [kn_original_positive_chart_pencil_as_formula _ _ ru,
    kn_original_positive_chart_pencil_as_formula _ _ rp,R,X]
  change knMassPullWeight M i*knMassPullWeight M j*M*
      (((P.charge/M:ℝ):ℂ)*knMassOrientedPencil (r/M) (P.spin/M) x Complex.I i j).re=
      ((P.charge:ℂ)*knMassOrientedPencil r P.spin x Complex.I i j).re
  have m : (M:ℂ)≠0 := Complex.ofReal_ne_zero.mpr P.mass_pos.ne'
  have C : (knMassPullWeight M i:ℂ)*(knMassPullWeight M j:ℂ)*(M:ℂ)*
      (((P.charge/M:ℝ):ℂ)*knMassOrientedPencil (r/M) (P.spin/M) x Complex.I i j)=
      (P.charge:ℂ)*knMassOrientedPencil r P.spin x Complex.I i j := by
    calc
      _=(P.charge:ℂ)*((knMassPullWeight M i:ℂ)*(knMassPullWeight M j:ℂ)*
          knMassOrientedPencil (r/M) (P.spin/M) x Complex.I i j) := by push_cast;field_simp [m]
      _=_ := by rw [kn_mass_full_pencil_two_slot_pull r P.spin x M P.mass_pos.ne' Complex.I i j]
  simpa only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    using congrArg Complex.re C

theorem kn_original_arbitrary_mass_written_EinsteinMaxwell_from_unit
    (unitProof:∀ (Q:Parameters),Q.M=1→∀ y∈actualKNPositiveOrientationBox (outer Q),
      EinsteinMaxwellAt (actualKNWrittenMetric Q) (readRealTwo (actualKNWrittenEM Q)) y)
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    EinsteinMaxwellAt (actualKNWrittenMetric P) (readRealTwo (actualKNWrittenEM P)) y := by
  let Q := knUnitMassParams P
  let F := readRealTwo (actualKNWrittenEM Q)
  have s (i j:KIx) : ContDiffOn ℝ ∞ (fun x=>F x i j) (actualKNPositiveOrientationBox (outer Q)) := by
    intro z hz
    have C : ContDiffAt ℝ ∞ (fun y => (Q.charge:ℂ)*actualKNWrittenPencil Q.spin y i j) z :=
      contDiffAt_const.mul (kn_actual_original_pencil_is_smooth Q z hz i j)
    exact ((Complex.reCLM.contDiff.contDiffAt.comp z C).contDiffWithinAt)
  have a (z:SpaceTimeModel) (hz:z∈actualKNPositiveOrientationBox (outer Q)) :
      (F z).transpose= -F z := by
    have A := (kn_actual_original_ernst_maxwell_alternating_and_closed Q z hz).2.1
    ext i j
    exact (congrArg Complex.re (A j i)).trans (Complex.neg_re _)
  let g := actualKNWrittenMetric P
  let B := knPhysicalFfromUnit P.M F
  let G := readRealTwo (actualKNWrittenEM P)
  have E := kn_true_physical_mass_model_electrovac P F s a (unitProof Q rfl) y hy
  have O := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have b : B =ᶠ[𝓝 y] G :=
    (show ∀ᶠ z in 𝓝 y,z∈actualKNPositiveOrientationBox (outer P) from O.mem_nhds hy).mono
      (kn_mass_pull_is_same_actual_electric_Faraday P)
  have d (i j k : KIx) : chartPartial (fun z=>B z i j) y k=
      chartPartial (fun z=>G z i j) y k := by
    have C : (fun z=>B z i j) =ᶠ[𝓝 y] (fun z=>G z i j) :=
      b.mono fun z hz=>congrArg (fun v:Matrix KIx KIx ℝ=>v i j) hz
    unfold chartPartial
    rw [C.fderiv_eq]
  have gd (i j k : KIx) : chartPartial (fun z=>hodgeTwo g B z i j) y k=
      chartPartial (fun z=>hodgeTwo g G z i j) y k := by
    have C : (fun z=>hodgeTwo g B z i j) =ᶠ[𝓝 y] (fun z=>hodgeTwo g G z i j) :=
      b.mono fun z hz=>by simp [hodgeTwo,raiseTwo,hz]
    unfold chartPartial
    rw [C.fderiv_eq]
  have p : B y=G y := kn_mass_pull_is_same_actual_electric_Faraday P y hy
  have S (i j:KIx) : emStress g B y i j=emStress g G y i j := by simp [emStress,raiseTwo,p]
  change EinsteinMaxwellAt g G y
  refine ⟨fun i j=>?_,fun i j k=>?_,fun i j k=>?_⟩
  · rw [←S];exact E.1 i j
  · have G0 := E.2.1 i j k
    change exteriorDerivative B y i j k=0 at G0
    simpa only [exteriorDerivative,d] using G0
  · have G0 := E.2.2 i j k
    change exteriorDerivative (hodgeTwo g B) y i j k=0 at G0
    simpa only [exteriorDerivative,gd] using G0

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_mass_pull_true_tensor_slots
#print axioms EMClassification.KNConverse.kn_mass_pull_is_same_actual_electric_Faraday
#print axioms EMClassification.KNConverse.kn_original_arbitrary_mass_written_EinsteinMaxwell_from_unit
