import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_SAME_NORMALIZED_TWIST_SLICE_SMOOTH
import TOD4_GRAPH_ACTUAL_REST_SAME_U_AND_MAXWELL_FOUR_LOG_MONOPOLE_SLOTS_R3
import integration_tod3.RestActualOriginalReceiptMassUnits

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- All four slots of the actual physical same-end Ernst/Maxwell pair.
The leading coefficients are the original ADM mass and the two signed
spherical fluxes. No extra full-chart twist, normalization at infinity,
or higher jet estimates are supplied to this theorem. -/
theorem actualOuter_original_receipt_U_Phi_same_ADM_and_both_charge_log_remainders
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (s : ℝ) (sC : D.cutRadius<s) (s0 : 0<s) :
    let C := D.A.toPhysicalChart
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let U := actualWeakErnstU (fun x=>C.ernst ψ (restTimeWrittenSlice τ x))
    let Φ := fun x=>C.complexPotential (restTimeWrittenSlice τ x)
    let m := D.sameADMMass
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    (∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun x=>(U x).re-restActualPureMonopole m x)) (I.length+2)) ∧
    (∀ I : List Ix3,restActualOrdinaryLogRate (restTrueCartesianIterated I (fun x=>(U x).im)) (I.length+2)) ∧
    (∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun x=>(Φ x).re-restActualPureMonopole Qe x)) (I.length+2)) ∧
    (∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun x=>(Φ x).im-restActualPureMonopole (-Qm) x)) (I.length+2)) := by
  intro C ψ U Φ m Qe Qm
  have L := actualOuter_same_physical_U_Phi_four_full_log_monopole_slots D.critical ψ D.productRadius
    (actualOuter_original_receipt_normalized_twist_smooth_on_its_own_end H τ D)
    D.cutDomain (actualOuter_original_receipt_same_normalized_twist_has_all_log_words H τ D)
  let β := (D.critical.coefficient (.inr false):ℂ)+Complex.I*(D.critical.coefficient (.inr true):ℂ)
  obtain ⟨E,M⟩ := rest_actual_same_Maxwell_charge_identifies_both_PhysicalMonopoles D.critical D.cutDomain s sC s0
  have re : β.re=Qe := by simp only [β,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero];exact E.symm
  have im : β.im= -Qm := by
    simp only [β,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,mul_zero,one_mul,zero_add]
    have Eq : Qm= -D.critical.coefficient (.inr true) := M
    rw [Eq,neg_neg]
  exact ⟨L.1,L.2.1,re ▸ L.2.2.1,im ▸ L.2.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_receipt_U_Phi_same_ADM_and_both_charge_log_remainders
