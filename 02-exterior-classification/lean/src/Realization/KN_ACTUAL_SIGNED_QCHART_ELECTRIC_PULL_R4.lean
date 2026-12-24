import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_ANALYTIC_R4
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_SMOOTH_R2
import integration_tod3.StationaryActualCovectorPull

/-! The real exterior derivative of the same electric one-form
commutes with the true nonlinear signed collar transition.
The radial gauge difference is not identified as the potential itself. -/
namespace EMClassification.KNConverse
open Set Filter
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def knOriginWrittenElectricCovector (P:Parameters) : WrittenCovector :=
  fun z=>∑ j:Ix4,(knOriginalWrittenElectricPotential P z j) • axisRead j

theorem kn_original_electric_covector_reads_slot
    (P:Parameters) (x:SpaceTimeModel) (i:Ix4) :
    knOriginWrittenElectricCovector P x (eAxis i)=knOriginalWrittenElectricPotential P x i := by
  simp [knOriginWrittenElectricCovector,axisRead,eAxis]

theorem kn_original_electric_actual_covector_differentiable
    (P:Parameters) (x:SpaceTimeModel) (h:0<axisRead 1 x) :
    DifferentiableAt ℝ (knOriginWrittenElectricCovector P) x := by
  let S := fun (i:Ix4) (z:SpaceTimeModel) => (knOriginalWrittenElectricPotential P z i) • axisRead i
  have A (i:Ix4) : DifferentiableAt ℝ (S i) x :=
    (kn_actual_signed_Q_potential_analytic P x h i).differentiableAt.smul (differentiableAt_const _)
  have E : knOriginWrittenElectricCovector P=(∑ i:Ix4,S i) := by
    funext z
    simp only [knOriginWrittenElectricCovector,Finset.sum_apply,S]
  rw [E]
  exact DifferentiableAt.sum fun i _=>A i

theorem kn_actual_signed_Q_electric_field_is_true_BL_pull
    (P:Parameters) (ε:ℝ) (x:SpaceTimeModel)
    (hx:x∈actualKNPositiveOrientationBox (outer P)) :
    actualCoordinatePull (originalKNSignedToBL P ε) (knOriginalWrittenElectricField P) x=
      knOriginalWrittenElectricField P x := by
  let f := originalKNSignedToBL P ε
  let A := knOriginWrittenElectricCovector P
  let V := actualKNPositiveOrientationBox (outer P)
  let R := fun r:ℝ=>ε*P.charge*r/radialDelta P r
  have Vo := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have F (y:SpaceTimeModel) (hy:y∈V) : ContDiffAt ℝ 2 f y :=
    ((kn_actual_signed_BL_transition_smoothOn P ε y hy).contDiffAt (Vo.mem_nhds hy)).of_le (by simp)
  have Ar : 0<axisRead 1 (f x) :=
    (kn_offshell_actual_written_exterior_positivity P (f x)
      (kn_actual_signed_BL_transition_maps_same_exterior P ε hx)).1
  have Ppull (z:SpaceTimeModel) (hz:z∈V) (i:Ix4) :
      Tod4.sectionPullOne f A z (eAxis i)=
        knOriginalWrittenElectricPotential P z i+R (axisRead 1 z)*(if i=1 then 1 else 0) := by
    unfold Tod4.sectionPullOne A knOriginWrittenElectricCovector
    simp only [ContinuousLinearMap.comp_apply,sum_apply,smul_apply,smul_eq_mul]
    have J (j:Ix4) : axisRead j (fderiv ℝ f z (eAxis i))=actualChartJacobian f z j i :=
      (actual_axis_jacobian f z ((F z hz).differentiableAt (by decide)) j i).symm
    simp only [J]
    exact kn_actual_signed_original_potential_pull_is_only_radial_change P ε z hz i
  have D (j:Ix4) : DifferentiableAt ℝ (fun z=>knOriginalWrittenElectricPotential P z j) x :=
    (kn_actual_signed_Q_potential_analytic P x (kn_offshell_actual_written_exterior_positivity P x hx).1 j).differentiableAt
  have R0 : DifferentiableAt ℝ R (axisRead 1 x) := by
    have H : radialDelta P (axisRead 1 x)≠0 :=
      (kn_offshell_actual_written_exterior_positivity P x hx).2.2.2.1.ne'
    unfold R radialDelta radialA
    fun_prop (disch := exact H)
  let Z := fun (i:Ix4) (z:SpaceTimeModel)=>R (axisRead 1 z)*(if i=1 then 1 else 0)
  have ZD (i:Ix4) : DifferentiableAt ℝ (Z i) x :=
    (R0.comp x (axisRead 1).differentiableAt).mul (differentiableAt_const _)
  have U (i j:Ix4) : chartPartial (fun z=>Tod4.sectionPullOne f A z (eAxis j)) x i=
      chartPartial (fun z=>knOriginalWrittenElectricPotential P z j) x i+chartPartial (Z j) x i := by
    have E : (fun z=>Tod4.sectionPullOne f A z (eAxis j))=ᶠ[𝓝 x]
        (fun z=>knOriginalWrittenElectricPotential P z j+Z j z) :=
      (show ∀ᶠ z in 𝓝 x,z∈V from Vo.mem_nhds hx).mono fun z hz=>Ppull z hz j
    unfold chartPartial
    rw [E.fderiv_eq]
    change fderiv ℝ ((fun z=>knOriginalWrittenElectricPotential P z j)+Z j) x (eAxis i)=_
    rw [((D j).hasFDerivAt.add (ZD j).hasFDerivAt).fderiv]
    rfl
  have E : writtenZetaExterior (fun z i=>A z (eAxis i))=knOriginalWrittenElectricField P := by
    funext z
    ext i j
    simp only [A,kn_original_electric_covector_reads_slot]
    rfl
  ext i j
  have J := actual_exterior_covector_chart_pull A f x (F x hx)
    (kn_original_electric_actual_covector_differentiable P (f x) Ar) i j
  rw [E] at J
  change chartPartial (fun z=>Tod4.sectionPullOne f A z (eAxis j)) x i-
    chartPartial (fun z=>Tod4.sectionPullOne f A z (eAxis i)) x j=_ at J
  rw [U,U] at J
  have Z0 : chartPartial (Z j) x i-chartPartial (Z i) x j=0 :=
    kn_actual_pure_radial_potential_change_is_closed R x R0 i j
  change _=chartPartial (fun z=>knOriginalWrittenElectricPotential P z j) x i-
    chartPartial (fun z=>knOriginalWrittenElectricPotential P z i) x j
  rw [←J]
  linarith

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_electric_actual_covector_differentiable
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_electric_field_is_true_BL_pull
