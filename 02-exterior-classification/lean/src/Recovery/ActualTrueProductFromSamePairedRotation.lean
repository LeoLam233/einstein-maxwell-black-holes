import integration_tod3.RecoveryActualPrescribedTrueProductRotation
import integration_tod3.RecoveryActualTrueProductSameADMMetric
import integration_tod3.SpinActualGrowingCorePairedRigidity

/-! §8 → §9 on the actual section. The zero spin cost applies to the
normal slots of the two *registered* fields. This same cost gives the
second-field-only Einstein equation, the vanishing first potential
differential, and inversion to the old Maxwell form, including β=0. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 StationaryTransform StationaryRicci SpinClifford SpinEnd PairedGeometry
  RestHarmonic EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_recovery_registered_equality_cost_yields_same_trueproduct_and_inverse
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H) (w : SpaceTimeModel→V4)
    (wSm : ∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω)
    (wT : ∀ y∈Ω,w y 0=1-registeredAngleD (originalU E) (Real.pi/2) y)
    (wC : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) y)=
      registeredPrimitiveTheta (originalU E) H 0 y)
    (x : SpaceTimeModel) (hx : x∈Ω) (un : originalU E x≠0) (s : ℝ) (hs : s=1 ∨ s= -1) :
    let t := Real.pi/2
    let U := originalU E
    let W := fun _ : ℝ=>w
    let G := registeredAngleMetric g U W t
    let A := registeredAngleFirst U Φ F H W t
    let B := registeredAngleSecond U H W t
    let N := restMassTrueGraphLapse G x
    let n := restMassTrueGraphNormal G x
    let X := actualRecoveryTrueProductShift G x
    let E₂ := fun v=> -frameTwoEval (readRealTwo B x) n.ofLp v
    MetricConnectionAt G x →
    (∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) v) →
    (∀ v z : SpaceTimeModel,chartB G x v z= -N^2*v 0*z 0+
      endMatrixPair (restMassPhysicalSpatialBlock G x)
        (actualRecoveryTrueSpatialPart v+v 0 • X) (actualRecoveryTrueSpatialPart z+z 0 • X)) ∧
    ∃ J : FourMatrix,ηLorentzFour=J.transpose*G x*J ∧ 0<s*J.det ∧
      J *ᵥ frameUnit 0=n.ofLp ∧
      ∀ S : ActualPairSlot,defectQuadratic S=0 →
        (∀ i : Ix3,S.E₁ i= -((J.transpose*readRealTwo A x*J) 0 i.succ)) →
        (∀ i : Ix3,S.B₁ i= -((J.transpose*physicalPointDual (G x) (readRealTwo A x) s*J) 0 i.succ)) →
        (∀ i : Ix3,S.magnetic i= -((J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ)) →
        A x=0 ∧ (∀ v z : Ix4→ℝ,frameTwoEval (readRealTwo B x) v z= -N*(v 0*E₂ z-z 0*E₂ v)) ∧
        (∀ i j,ricci G x i j=2*emStress G (readRealTwo B) x i j) ∧
        chartPotentialOne (fun y=>Φ y/U y) x=0 ∧
        (∀ β : ℂ,Φ x=β*U x→F x=scaleForm (β*(U x/star (U x)))
          (realFrameComplexPull (actualRankB stationTime (w x)) (B x))) := by
  intro t U W G A B N n X E₂ connection pos
  obtain ⟨phys,d₁,_,s₁,s₂⟩ := actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals
    Ω g E Φ F H P w wSm wT wC x hx un
  have lor : (G x).det<0 := phys.1.1
  have sy : (G x).transpose=G x := actual_registered_metric_symmetry g U W P.gSymm t x
  refine ⟨actual_recovery_forward_true_product_same_registered_metric_all_vectors G x connection lor sy pos,?_⟩
  obtain ⟨nP,J,jP,jG,jT,jS,jn⟩ := actual_recovery_same_spacelike_section_has_original_oriented_normal_frame
    G x connection lor sy pos s hs
  refine ⟨J,jG,jP,jn,?_⟩
  intro S cost e₁ b₁ b₂
  obtain ⟨_,ez,bz,_,mz⟩ := actual_same_paired_defect_zero_erases_original_fields S cost
  have er (i : Ix3) : (J.transpose*readRealTwo A x*J) 0 i.succ=0 := by
    have k := e₁ i
    rw [ez,Pi.zero_apply] at k
    linarith only [k]
  have br (i : Ix3) : (J.transpose*physicalPointDual (G x) (readRealTwo A x) s*J) 0 i.succ=0 := by
    have k := b₁ i
    rw [bz,Pi.zero_apply] at k
    linarith only [k]
  have cr (i : Ix3) : (J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ=0 := by
    have k := b₂ i
    rw [mz,Pi.zero_apply] at k
    linarith only [k]
  have sk (D : SpaceTimeModel→Two) (h : skew (D x)) (i j : Ix4) :
      readRealTwo D x i j= -readRealTwo D x j i := congrArg Complex.re (h i j)
  have zeroR : readRealTwo A x=0 :=
    actual_recovery_first_zero_from_original_normal_fields (G x) _ J s hs lor jP jG (sk A s₁) er br
  have zeroA : A x=0 := actual_recovery_selfdual_real_zero_forces_entire_original_complex_field_zero G A x d₁ zeroR
  refine ⟨zeroA,?_,?_,?_,?_⟩
  · intro v z
    have R := actual_recovery_same_adapted_second_is_negative_clock_wedge_normal_electric
      (G x) (readRealTwo B x) J s N hs lor jP jG (sk B s₂) nP.ne' jT jS cr v z
    simpa only [jn] using R
  · intro i j
    have a := phys.1.2.1 i j
    change ricci G x i j=2*(emStress G (readRealTwo A) x i j+emStress G (readRealTwo B) x i j) at a
    have zero : emStress G (readRealTwo A) x i j=0 := by
      simp [emStress,raiseTwo,zeroR]
    simpa only [zero,zero_add] using a
  · have pot := phys.2.1
    change iTwo (realToComplexSlot stationTime) (A x)=chartPotentialOne (fun y=>Φ y/chiAngle (U y) t) x at pot
    have chip : (fun y=>Φ y/chiAngle (U y) t)=(fun y=>Φ y/U y) :=
      funext (fun y=>congrArg (fun c : ℂ=>Φ y/c) (KNConverse.kn_sZero_actual_angle_uses_U (U y)))
    rw [chip,zeroA] at pot
    rw [←pot]
    funext i
    simp [iTwo]
  · intro β hΦ
    have hsum : (∑ i : Ix4,stationTime i*w x i)=1-registeredAngleD U t x := by
      simpa [stationTime,ite_mul] using wT x hx
    exact actual_sZero_stationary_old_Maxwell_inverse U Φ F H W x β un hΦ hsum zeroA

#print axioms actual_recovery_registered_equality_cost_yields_same_trueproduct_and_inverse
end
end EMClassification.Tod3.Recovery
