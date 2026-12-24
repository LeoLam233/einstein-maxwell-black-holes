import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_R3
import TOD2_REALIZATION_KN_ACTUAL_ELECTRIC_POTENTIAL_IDENTIFICATION_R7
import TOD4_EXTERIOR_ONE_NATURAL_R3

/-! Actual BL versus signed Eddington–Finkelstein Kerr–Newman
potential, in the same positive angular chart. The discrepancy
is precisely ε Qr dr/Δ, whose true exterior derivative vanishes
on the overlap, so the actual curvature, not the gauge choice,
glues. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def knOriginalRemainderRadialOne
    (P:Parameters) (sign:ℝ) (x:SpaceTimeModel) (i:KIx) : ℝ :=
  sign*P.charge*axisRead 1 x/radialDelta P (axisRead 1 x)*(if i=1 then 1 else 0)

theorem kn_actual_original_real_electric_potential_slots
    (P:Parameters) (x:SpaceTimeModel) (i:KIx) :
    knOriginalWrittenElectricPotential P x i=
      -P.charge*axisRead 1 x/(sigma P (axisRead 1 x) (actualKNWrittenS x))*
        ((if i=0 then 1 else 0)-P.spin*actualKNWrittenS x*(if i=3 then 1 else 0)) := by
  unfold knOriginalWrittenElectricPotential
  rw [kn_actual_written_eta_read_positive_angle]
  unfold knEta knCot actualKNWrittenS
  have Z : (((axisRead 2 x : ℝ) : ℂ)^2).re=(axisRead 2 x)^2 := by
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  fin_cases i <;> simp [Complex.mul_re,Complex.sub_re,Z]

theorem kn_actual_signed_original_potential_pull_is_only_radial_change
    (P:Parameters) (sign:ℝ) (x:SpaceTimeModel)
    (h:x∈actualKNPositiveOrientationBox (outer P)) (i:KIx) :
    (∑ j:KIx,knOriginalWrittenElectricPotential P (originalKNSignedToBL P sign x) j*
      actualChartJacobian (originalKNSignedToBL P sign) x j i)=
      knOriginalWrittenElectricPotential P x i+knOriginalRemainderRadialOne P sign x i := by
  let y := originalKNSignedToBL P sign x
  let r := axisRead 1 x
  let s := actualKNWrittenS x
  let A := radialA P r
  let σ := sigma P r s
  let Δ := radialDelta P r
  have H := kn_offshell_actual_written_exterior_positivity P x h
  have σ0 : σ≠0 := H.2.2.2.2.ne'
  have D0 : Δ≠0 := H.2.2.2.1.ne'
  obtain ⟨rY,zY⟩ := kn_actual_signed_to_BL_preserves_r_and_q P sign x
  have sY : actualKNWrittenS y=s := by unfold s actualKNWrittenS y;rw [zY]
  have U (j:KIx) : knOriginalWrittenElectricPotential P y j =
      -P.charge*r/σ*((if j=0 then 1 else 0)-P.spin*s*(if j=3 then 1 else 0)) := by
    rw [kn_actual_original_real_electric_potential_slots,rY,sY]
  have V : knOriginalWrittenElectricPotential P x i =
      -P.charge*r/σ*((if i=0 then 1 else 0)-P.spin*s*(if i=3 then 1 else 0)) :=
    kn_actual_original_real_electric_potential_slots P x i
  have qr : outer P<axisRead 1 x := h.1
  change (∑ j:KIx,knOriginalWrittenElectricPotential P y j*
      actualChartJacobian (originalKNSignedToBL P sign) x j i)=_
  simp only [U,V,kn_actual_signed_to_BL_chart_jacobian P sign x qr,Fin.sum_univ_four,
    knOriginalRemainderRadialOne]
  change _= -P.charge*r/σ*((if i=0 then 1 else 0)-P.spin*s*(if i=3 then 1 else 0))+
    sign*P.charge*r/Δ*(if i=1 then 1 else 0)
  fin_cases i <;> simp
  change -(-(P.charge*r)/σ*(sign*(A/Δ)))+
    -(P.charge*r)/σ*(P.spin*s)*(sign*(P.spin/Δ)) = sign*P.charge*r/Δ
  have Eq : A-P.spin^2*s=σ := rfl
  field_simp [σ0,D0]
  rw [←Eq]
  ring

theorem kn_actual_pure_radial_potential_change_is_closed
    (f:ℝ→ℝ) (x:SpaceTimeModel) (F:DifferentiableAt ℝ f (axisRead 1 x)) (i j:KIx) :
    chartPartial (fun z=>f (axisRead 1 z)*(if j=1 then 1 else 0)) x i-
    chartPartial (fun z=>f (axisRead 1 z)*(if i=1 then 1 else 0)) x j=0 := by
  by_cases I:i=1
  · by_cases J:j=1
    · subst i j
      simp
    · subst i
      simp only [J,ite_false,ite_true,mul_zero,mul_one]
      have H : chartPartial (fun z=>f (axisRead 1 z)) x j=0 := by
        have C : HasFDerivAt (fun z=>f (axisRead 1 z)) _ x :=
          F.hasFDerivAt.comp x (axisRead 1).hasFDerivAt
        unfold chartPartial
        rw [C.fderiv]
        simp [axisRead,eAxis,Ne.symm J]
      have Z : chartPartial (fun _ : SpaceTimeModel => (0:ℝ)) x 1=0 := by
        simp [chartPartial]
      simp only [H,Z,sub_self]
  · by_cases J:j=1
    · subst j
      simp only [I,ite_false,ite_true,mul_zero,mul_one]
      have H : chartPartial (fun z=>f (axisRead 1 z)) x i=0 := by
        have C : HasFDerivAt (fun z=>f (axisRead 1 z)) _ x :=
          F.hasFDerivAt.comp x (axisRead 1).hasFDerivAt
        unfold chartPartial
        rw [C.fderiv]
        simp [axisRead,eAxis,Ne.symm I]
      have Z : chartPartial (fun _ : SpaceTimeModel => (0:ℝ)) x 1=0 := by
        simp [chartPartial]
      simp only [H,Z,sub_self]
    · simp [I,J,chartPartial]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_original_potential_pull_is_only_radial_change
#print axioms EMClassification.KNConverse.kn_actual_pure_radial_potential_change_is_closed
