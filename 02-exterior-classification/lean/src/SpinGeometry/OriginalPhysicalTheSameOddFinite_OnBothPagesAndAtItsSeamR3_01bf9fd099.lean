import C30RSeatSpin.OriginalPhysicalTheSameRegularFiniteAxisGivesAConnectedPositiveHalfAndAnActualApproachToEverySeamPoint
import C30RSeatSpin.OriginalPhysicalTheSameOddFiniteGraphSuppliesItsOwnPhysicalCopyIsometryAndNegativeNormalDeterminantR3

/-! These are the actual signed graph rooms, not a second atlas.
The regular first coordinate identifies which page is the original
half, and the reflected coordinate is precisely the one used to
extend the induced physical metric. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd
open scoped Topology Matrix ContDiff
noncomputable section
set_option autoImplicit false

structure ActualFinitePhysicalCrossingForOrientation {X : Type*} [TopologicalSpace X]
    (A : ActualSpatialMetricAtlas X) (U : Set X) (ρ : X≃ₜ X) (p : X) where
  room : ActualSpinMetricDoubleRoom X
  ambient : Cov2
  oddHeight : SpaceModel→ℝ
  chartExact : A.chart p=room.chart
  metricExact : A.metric p=room.gram
  targetConvex : Convex ℝ room.chart.target
  positivePage : ∀x∈room.chart.source,x∈U ↔ 0<room.chart x 0
  keepsRoom : ∀x∈room.chart.source,ρ x∈room.chart.source
  reflectsNormal : ∀x∈room.chart.source,room.chart (ρ x)=actualGraphFaceReflect (room.chart x)
  actualInduced : ∀y∈room.chart.target,room.gram y=actualStationaryGraphWrittenMetric ambient oddHeight y
  ambientParity : actualGraphFaceMetricPull ambient=ambient
  heightParity : ∀y,oddHeight (actualGraphFaceReflect y)= -oddHeight y
  heightDiff : ∀y∈room.chart.target,DifferentiableAt ℝ oddHeight y

theorem the_same_odd_finite_physical_crossing_pays_its_connected_original_part_and_negative_native_reflection_without_any_choice_of_hand
    {X : Type*} [TopologicalSpace X] {A : ActualSpatialMetricAtlas X} {U : Set X} {ρ : X≃ₜ X} {p : X}
    (B : ActualFinitePhysicalCrossingForOrientation A U ρ p)
    (hp : p∉U) (rp : ρ p∉U) :
    (((A.chart p).source∩U).Nonempty ∧ IsPreconnected ((A.chart p).source∩U) ∧ p∈closure U) ∧
    ∀x∈(A.chart p).source,ρ x∈(A.chart p).source ∧
      ContDiffAt ℝ ∞ (A.chart p ∘ ρ ∘ (A.chart p).symm) (A.chart p x) ∧
      (actualSpatialJacobian (A.chart p ∘ ρ ∘ (A.chart p).symm) (A.chart p x)).det= -1 := by
  have ps : p∈B.room.chart.source := B.chartExact ▸ A.memSource p
  have axis : B.room.chart p 0=0 := by
    have pp : B.room.chart p 0≤0 := le_of_not_gt (fun c=>hp ((B.positivePage p ps).mpr c))
    have rr : B.room.chart (ρ p) 0≤0 :=
      le_of_not_gt (fun c=>rp ((B.positivePage (ρ p) (B.keepsRoom p ps)).mpr c))
    rw [B.reflectsNormal p ps,actualGraphFaceReflect_slot] at rr
    simp [actualGraphFaceSign] at rr
    exact le_antisymm pp rr
  let ℓ : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) 0
  have one : ℓ (endUnitAxis 0)=1 := by
    change endUnitAxis (0:Ix3) 0=1
    simp [endUnitAxis]
  have pos : ∀x∈B.room.chart.source,x∈U ↔ 0<ℓ (B.room.chart x) := B.positivePage
  obtain ⟨co,cl⟩ := the_actual_regular_finite_chart_has_a_connected_positive_part_and_its_zero_normal_points_are_in_the_original_closure
    B.room.chart U ℓ (endUnitAxis 0) one B.targetConvex pos
  obtain ⟨dense,ne⟩ := cl p ps axis
  rw [B.chartExact]
  refine ⟨⟨ne,co,dense⟩,?_⟩
  intro x sx
  obtain ⟨par,dh⟩ :=
    the_same_odd_physical_graph_is_compatible_with_its_actual_copy_and_its_regular_normal_reversal_has_negative_determinant
      B.room ρ B.keepsRoom B.reflectsNormal B.ambient B.oddHeight B.actualInduced B.ambientParity
      B.heightParity B.heightDiff x sx
  refine ⟨B.keepsRoom x sx,?_,?_⟩
  · exact par.1
  · exact dh

#print axioms the_same_odd_finite_physical_crossing_pays_its_connected_original_part_and_negative_native_reflection_without_any_choice_of_hand
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
