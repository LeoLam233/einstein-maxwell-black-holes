import TOD4_ACTUAL_ORIENTATION_R6
import TOD4_GLOBAL_ACTUAL_MAGNETIC_R9

/-! The original §5 pair of invariant real potentials, on a single
oriented actual D∞, before any parameter transform or projective
division. No orientation, periods or potential functions are added
to the original ClassificationInput. -/
namespace EMClassification.Tod4
open Set
open scoped Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem originalStationaryMaxwellBothPotentials
    (H : ClassificationInput (M:=M) (S:=S)) (b : H.outside) (orientationSheet : Bool) :
    ∃ o : ActualOrientationOn H.outside,
      o.sign b.val (extChartAt STModel b.val b.val) = signFromSheet orientationSheet ∧
      ∃ a c : M → ℝ,
      (∀ x ∈ H.outside, HasMFDerivAt STModel RModel a x (H.F x (H.T x))) ∧
      (∀ x ∈ H.outside, HasMFDerivAt STModel RModel c x (actualOrientedDual o H.g H.F x (H.T x))) ∧
      (∀ x ∈ H.outside, ∀ t : ℝ, a (H.flow.eval t x) = a x) ∧
      (∀ x ∈ H.outside, ∀ t : ℝ, c (H.flow.eval t x) = c x) := by
  obtain ⟨o,ho⟩ := actualExteriorOrientation H b orientationSheet
  obtain ⟨a,ha,hstatA⟩ := actualGlobalElectricPrimitive_stationary H
  obtain ⟨c,hc,hstatC⟩ := actualGlobalMagneticPrimitive_stationary H o
  exact ⟨o,ho,a,c,ha,hc,hstatA,hstatC⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.originalStationaryMaxwellBothPotentials