import TOD4_ACTUAL_END_ORIENTATION_R4
import TOD4_ACTUAL_ORIGINAL_BOTH_POTENTIALS_R4

/-! Select the prescribed AF orientation first, then construct both
global Maxwell potentials on that same actual exterior. No relative
duality sign is left between the selected end and the two primitives. -/
namespace EMClassification.Tod4
open Set
open scoped Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem originalStationaryMaxwell_selectedEnd_both
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ x : SpaceModel, ∃ _hx : H.R < ‖x‖, ∃ p : H.outside, p.val = H.tailSweep (0,x) ∧
      ∃ o : ActualOrientationOn H.outside,
      0 < o.sign p.val (extChartAt STModel p.val p.val) *
        (writtenCoordMatrix (originalEndWrittenFrame H p.val 0 x)).det ∧
      ∃ a b : M → ℝ,
        (∀ y ∈ H.outside, HasMFDerivAt STModel RModel a y (H.F y (H.T y))) ∧
        (∀ y ∈ H.outside, HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y))) ∧
        (∀ y ∈ H.outside, ∀ t : ℝ, a (H.flow.eval t y) = a y) ∧
        (∀ y ∈ H.outside, ∀ t : ℝ, b (H.flow.eval t y) = b y) := by
  obtain ⟨x,hx,p,hp,o,ho⟩ := originalExteriorOrientation_selectedEnd H
  obtain ⟨a,ha,haS⟩ := actualGlobalElectricPrimitive_stationary H
  obtain ⟨b,hb,hbS⟩ := actualGlobalMagneticPrimitive_stationary H o
  exact ⟨x,hx,p,hp,o,ho,a,b,ha,hb,haS,hbS⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.originalStationaryMaxwell_selectedEnd_both
