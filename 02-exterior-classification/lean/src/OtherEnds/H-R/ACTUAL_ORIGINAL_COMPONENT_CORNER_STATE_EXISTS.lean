import TOD6_OTHER_END_ACTUAL_ONE_CORNER_NORMAL_AND_ALL_EXACT_PRESSURE_EIGENROWS
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Native coordinate view of one actual cut corner. This predicate retains
the same two directions throughout the four literal KID equations. -/
def OriginalKIDEndContext.OtherEndGenuineCornerPairAt
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (x : SpaceModel)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (v w : SpaceModel) : Prop :=
        let p := Q.selectedEnd.ι x
        let J := mfderiv CutModel STModel Q.selectedEnd.ι x
        let G := Q.actualOtherEndNativeFrameMetric x
        let L := Q.actualOtherEndNativeKillingSkewMatrix x
        let D := physicalPointDual G L s
        let k : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => v i)
        let m : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => w i)
        let f := endMatrixPair (Q.endMetric x) (Q.otherEndNativeRealRaisedField s false x) w
        let g := endMatrixPair (Q.endMetric x) (Q.otherEndNativeRealRaisedField s true x) w
        Q.raw.g p (J v) (J v) = 1 ∧ Q.raw.g p (J w) (J w) = 1 ∧ v ≠ w ∧
        OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι x l.germ (Q.endMetric x) w ∧
        (∀ j, ∑ i, k i*L i j = (-f)*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, m i*L i j = f*(∑ i, m i*G i j)) ∧
        (∀ j, ∑ i, k i*D i j = (-g)*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, m i*D i j = g*(∑ i, m i*G i j)) ∧
        (∑ i, Q.normOriginalKIDValueVec x i*k i) = 0 ∧
        (∑ i, Q.normOriginalKIDValueVec x i*m i) = 0

/-- Complete selected-component label and the actual pair of directions to
which a later arclength/continuation room refers. States can be quantified
universally, so a change of local defining functions does not change the bound. -/
structure OtherEndOriginalComponentCornerState (Q : OriginalKIDEndContext (M:=M) (S:=S))
    (x₀ : Q.raw.outside) (s : ℝ) where
  x : SpaceModel
  l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)
  v : SpaceModel
  w : SpaceModel
  marked : l.point = Q.selectedEnd.ι x
  outside_boundary : l.point ∉ Q.raw.outside
  in_component_closure : l ∈ closure {k | ∃ p ∈ Q.raw.cutComponent x₀, p.val = k.point}
  future : l.point ∈ Q.raw.HplusClosed
  past : l.point ∈ Q.raw.HminusClosed
  data : Q.OtherEndGenuineCornerPairAt s x l v w

theorem OriginalKIDEndContext.other_end_actual_original_component_corner_state_exists
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ → ∀ x₀ : Q.raw.outside,
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ p ∈ Q.raw.cutComponent x₀, p.val = k.point} →
      l.point ∈ Q.raw.HplusClosed → l.point ∈ Q.raw.HminusClosed →
      ∃ h : OtherEndOriginalComponentCornerState Q x₀ s, h.x=x ∧ h.l=l := by
  obtain ⟨R,hR,hS⟩ := Q.other_end_actual_one_spatial_corner_pair_has_genuine_pressure_eigenvalue_rows s hs
  refine ⟨R,hR,?_⟩
  intro x hx x₀ l he ho hCl hP hM
  obtain ⟨v,w,h₁⟩ := hS x hx l he hP hM
  exact ⟨⟨x,l,v,w,he,ho,hCl,hP,hM,h₁⟩,rfl,rfl⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_original_component_corner_state_exists
