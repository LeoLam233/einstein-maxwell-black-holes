import integration_tod3.RecoveryActualVanishingTrueSpinCostInThePhysicalNativeRotatedChartForcesTheOriginalForwardSection
import integration_tod3.PairedFluxActualHorizontalGaussSlot

/-! Once beta=1, p=N, X=b=0, the paired book has m=N+1/2.
Measure E1, B1 and the magnetic part of F2 on the very same genuine
normal triad. From the field curvature identity B+Q=m c the
existing physical book can then be constructed with those entries;
none of its coordinate-to-field identifications are hypotheses. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform PairedGeometry SwitchedFlux EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2650000

theorem actual_recovery_the_positive_static_native_pair_is_measured_from_its_original_two_fields
    (G F₁ F₂:Cov2) (y:SpaceTimeModel) (J:FourMatrix) (sg N:ℝ) (np:0<N) (K:M3) (c:V3) :
    let e:=actualPairElectricWritten F₁ y J
    let b:=actualPairMagneticWritten G F₁ y J sg
    let B:=actualPairMagneticWritten G F₂ y J sg
    B+b=(N+1/2) • c →
    ∃S:ActualPairSlot,S.a=1 ∧ S.j=0 ∧ S.p=N ∧ S.n=N ∧ S.m=N+1/2 ∧ S.K₂=matrixSq K ∧ S.c=c ∧
      (∀i,S.E₁ i= -((J.transpose*F₁ y*J) 0 i.succ)) ∧
      (∀i,S.B₁ i= -((J.transpose*physicalPointDual (G y) (F₁ y) sg*J) 0 i.succ)) ∧
      (∀i,S.magnetic i= -((J.transpose*physicalPointDual (G y) (F₂ y) sg*J) 0 i.succ)) ∧
      defectQuadratic S=matrixSq K+sq3 e+sq3 b+sq3 c := by
  intro e b B curv
  have mag:B+qRaw 1 0 e b=(N+1/2) • c:=by simpa [qRaw] using curv
  have w:sq3 (0:V3)+(0:ℝ)^2=1+N^2-N^2-((1:ℝ)^2+0^2):=by simp [sq3,dot3]
  let S:=actualPairedSlotOfSameFields K 0 c e b B 1 0 N N (N+1/2) 0 np.le (by linarith) (by linarith) (by ring) w mag
  exact ⟨S,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(fun _=>rfl),(fun _=>rfl),(fun _=>rfl),rfl⟩

theorem actual_recovery_zero_measured_static_cost_erases_all_three_true_normal_Maxwell_slots
    (G F₁ F₂:Cov2) (y:SpaceTimeModel) (J:FourMatrix) (sg N:ℝ) (np:0<N) (K:M3) (c:V3) :
    let e:=actualPairElectricWritten F₁ y J
    let b:=actualPairMagneticWritten G F₁ y J sg
    let B:=actualPairMagneticWritten G F₂ y J sg
    B+b=(N+1/2) • c → matrixSq K+sq3 e+sq3 b+sq3 c=0 →
    ∃S:ActualPairSlot,defectQuadratic S=0 ∧
      (∀i,S.E₁ i= -((J.transpose*F₁ y*J) 0 i.succ)) ∧
      (∀i,S.B₁ i= -((J.transpose*physicalPointDual (G y) (F₁ y) sg*J) 0 i.succ)) ∧
      (∀i,S.magnetic i= -((J.transpose*physicalPointDual (G y) (F₂ y) sg*J) 0 i.succ)) := by
  intro e b B curv zero
  obtain ⟨S,_,_,_,_,_,_,_,a,bb,cc,defect⟩:=actual_recovery_the_positive_static_native_pair_is_measured_from_its_original_two_fields G F₁ F₂ y J sg N np K c curv
  exact ⟨S,defect.trans zero,a,bb,cc⟩

#print axioms actual_recovery_the_positive_static_native_pair_is_measured_from_its_original_two_fields
#print axioms actual_recovery_zero_measured_static_cost_erases_all_three_true_normal_Maxwell_slots
end
end EMClassification.Tod3.Recovery