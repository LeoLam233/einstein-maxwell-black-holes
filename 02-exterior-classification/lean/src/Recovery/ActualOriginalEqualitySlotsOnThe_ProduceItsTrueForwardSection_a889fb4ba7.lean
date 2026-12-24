import integration_tod3.RecoveryActualPositiveStaticNormAndRealMaxwellPullFromTheOriginalRegisteredEquality
import integration_tod3.RecoveryActualTrueNormalElectricAndThreeScalarDerivativeRowsDetermineEveryOriginalSliceSlot

/-! In the actual s=0 rotation chart, the vanishing spin cost on its
actual measured normal triad and the three first-order spatial lapse
equations determine the exact true forward static section. The real
and imaginary components come from the same original Maxwell form. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 StationaryTransform StationaryRicci SpinClifford SpinEnd PairedGeometry
  RestHarmonic EMClassification.PairedFlux KNConverse
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000

theorem actual_recovery_registered_positive_static_equality_supplies_the_complete_forward_section_before_any_model
    (Ω:Set SpaceTimeModel) (g:Cov2) (E Φ:SpaceTimeModel→ℂ) (F H:SpaceTimeModel→Two)
    (P:ActualOriginalRotationChart Ω g E Φ F H) (w:SpaceTimeModel→V4)
    (wSm:∀i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wT:∀y∈Ω,w y 0=1-registeredAngleD (originalU E) (Real.pi/2) y)
    (wC:∀y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=registeredPrimitiveTheta (originalU E) H 0 y)
    (x:SpaceTimeModel) (hx:x∈Ω) (s:ℝ) (hs:s=1 ∨ s= -1) (p β b d₀:ℝ) :
    let t:=Real.pi/2
    let U:=originalU E
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W t
    let A:=registeredAngleFirst U Φ F H W t
    let B:=registeredAngleSecond U H W t
    let N:=restMassTrueGraphLapse G x
    let n:=restMassTrueGraphNormal G x
    let h:=restMassPhysicalSpatialBlock G x
    let J₀:=actualRankA stationTime (w x) (mpScale N)
    let E₂:=fun v=> -frameTwoEval (readRealTwo B x) n.ofLp v
    let dN:=fderiv ℝ (restMassTrueGraphLapse G) x
    0<N → 0<p → 0≤β → d₀=0 → p^2-N^2=d₀^2 → 1-β^2-d₀^2=0 → b^2≤1-β^2-d₀^2 →
    U x=(1+p-b*Complex.I)⁻¹ → Φ x=β*U x →
    MetricConnectionAt G x → (∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic h v) →
    actualRecoveryTrueProductShift G x=0 → (∀a:Ix3,dN (eAxis a.succ)=N*E₂ (frameUnit a.succ)) →
    ∃J:FourMatrix,ηLorentzFour=J.transpose*G x*J ∧ 0<s*J.det ∧ J *ᵥ frameUnit 0=n.ofLp ∧
      ∀S:ActualPairSlot,defectQuadratic S=0 →
      (∀i:Ix3,S.E₁ i= -((J.transpose*readRealTwo A x*J) 0 i.succ)) →
      (∀i:Ix3,S.B₁ i= -((J.transpose*physicalPointDual (G x) (readRealTwo A x) s*J) 0 i.succ)) →
      (∀i:Ix3,S.magnetic i= -((J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ)) →
      A x=0 ∧ G x=(mpScale N) • (J₀.transpose*g x*J₀) ∧
      readRealTwo B x=J₀.transpose*readRealTwo F x*J₀ ∧ readImagTwo B x=J₀.transpose*readImagTwo F x*J₀ ∧
      actualRecoveryForwardStaticSlots N h (eAxis 0) (axisRead 0).toLinearMap dN.toLinearMap restActualGraphProjection.toLinearMap
        (actualRecoveryRealTwoLegs (chartB G x)) (actualRecoveryRealTwoLegs (chartB (readRealTwo B) x)) := by
  intro t U W G A B N n h J₀ E₂ dN npos ppos bp z₀ roots zero az read pot conn pos shift first
  obtain ⟨_,bo,_,_,un,real,scale⟩:=actual_recovery_positive_static_real_phase_and_transformation_scale_are_forced npos ppos bp z₀ roots zero az (U x) read
  have scale₀:registeredAngleD U t x=mpScale N:=by
    change Complex.normSq (chiAngle (U x) (Real.pi/2))=_
    rwa [kn_sZero_actual_angle_uses_U]
  have sc:G x=(mpScale N) • (J₀.transpose*g x*J₀):=by
    change (registeredAngleD U t x) • (((actualRankA stationTime (w x) (registeredAngleD U t x)).transpose*g x)*
      actualRankA stationTime (w x) (registeredAngleD U t x))=_
    rw [scale₀]
  obtain ⟨metric,J,jg,jp,jn,eval⟩:=actual_recovery_registered_equality_cost_yields_same_trueproduct_and_inverse Ω g E Φ F H P w wSm wT wC x hx un s hs conn pos
  have raw (v a:SpaceTimeModel) : chartB G x v a= -N^2*v 0*a 0+endMatrixPair h (restActualGraphProjection v) (restActualGraphProjection a):=by
    have k:=metric v a
    rw [shift,smul_zero,smul_zero,add_zero,add_zero] at k
    exact k
  refine ⟨J,jg,jp,jn,?_⟩
  intro S cost r₁ m₁ m₂
  obtain ⟨a0,f₂,_,_,_⟩:=eval S cost r₁ m₁ m₂
  have ct:(∑i,stationTime i*w x i)=1-registeredAngleD U t x:=by simpa [stationTime,ite_mul] using wT x hx
  have phi:Φ x=U x:=by rwa [bo,Complex.ofReal_one,one_mul] at pot
  obtain ⟨_,re,im⟩:=actual_recovery_unit_static_branch_gives_the_forward_same_original_complex_Maxwell_tensor U Φ F H W x un real phi ct a0
  change (actualRankA stationTime (w x) (registeredAngleD U t x)).transpose*readRealTwo F x*actualRankA stationTime (w x) (registeredAngleD U t x)=readRealTwo B x at re
  change (actualRankA stationTime (w x) (registeredAngleD U t x)).transpose*readImagTwo F x*actualRankA stationTime (w x) (registeredAngleD U t x)=readImagTwo B x at im
  rw [scale₀] at re im
  exact ⟨a0,sc,re.symm,im.symm,actual_recovery_same_zero_shift_metric_and_normal_electric_field_give_the_forward_horizontal_slots
    G (readRealTwo B) x N h dN E₂ raw f₂ first⟩

#print axioms actual_recovery_registered_positive_static_equality_supplies_the_complete_forward_section_before_any_model
end
end EMClassification.Tod3.Recovery