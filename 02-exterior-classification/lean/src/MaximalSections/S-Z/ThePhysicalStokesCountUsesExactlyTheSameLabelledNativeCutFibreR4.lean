import C30RSeatEndsTheSinglePhysicalBumpOfTheSignedSectionProducesRealDisjointAngularInverseReadersForExactlyItsOwnFrozenReferenceBranchesR6

namespace EMClassification.Tod4
open Set Function Topology C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

private theorem markedUniqueTransfer {I : Type*} {X A : I → Type*}
    (P : (i : I) → X i → Prop)
    (e : ∀ i, {x : X i // P i x} ≃ A i)
    (count : ExistsUnique (fun z : Sigma X => P z.1 z.2)) :
    Nonempty (Sigma A) ∧ Subsingleton (Sigma A) := by
  let pack (x : Sigma A) : {z : Sigma X // P z.1 z.2} :=
    let w := (e x.1).symm x.2
    ⟨⟨x.1,w.val⟩,w.property⟩
  let unpack (z : {z : Sigma X // P z.1 z.2}) : Sigma A :=
    ⟨z.val.1,e z.val.1 ⟨z.val.2,z.property⟩⟩
  have left : LeftInverse unpack pack := by
    rintro ⟨i,x⟩
    change Sigma.mk i (e i ((e i).symm x)) = Sigma.mk i x
    rw [(e i).apply_symm_apply]
  obtain ⟨z,Z,U⟩ := count
  refine ⟨⟨unpack ⟨z,Z⟩⟩,⟨?_⟩⟩
  intro a c
  apply left.injective
  apply Subtype.ext
  exact (U (pack a).val (pack a).property).trans (U (pack c).val (pack c).property).symm

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M := M) (S := S)} {R : OriginalC30RSignedDegreeSection H}

/-- The unique original Stokes-counted real-radius event is the unique
labelled physical reference event. The correspondence keeps the original
component, signed radius, angle, and target orbit. -/
theorem c30rTod5_original_unit_material_reference_count_pays_exact_subsingleton_native_source_branches
    (D : ∀ i : edgeComponents R.sectionSet, PhysicalReferenceForOneOriginalMark R i)
    (v : ∀ i, ↥(Ioo (0 : ℝ) (D i).a))
    (b : (i : edgeComponents R.sectionSet) → ℝ × ↥i.val → OrbitSpace H.flow H.outside)
    (read : ∀ i (r : ↥(Ioo (0 : ℝ) (D i).a)) y, b i (r.val,y) = (D i).b (r,y))
    (q : OrbitSpace H.flow H.outside)
    (count : ExistsUnique (fun z : (i : edgeComponents R.sectionSet) × (ℝ × ↥i.val) =>
      z.2.1 ∈ Ioo (0 : ℝ) (v z.1).val ∧ b z.1 z.2 = q)) :
    Nonempty ((i : edgeComponents R.sectionSet) × actualSourceBranchFibre (D i) (v i).val q) ∧
    Subsingleton ((i : edgeComponents R.sectionSet) × actualSourceBranchFibre (D i) (v i).val q) := by
  let I := edgeComponents R.sectionSet
  let X (i : I) := ℝ × ↥i.val
  let A (i : I) := actualSourceBranchFibre (D i) (v i).val q
  let P (i : I) (z : X i) : Prop := z.1 ∈ Ioo (0 : ℝ) (v i).val ∧ b i z = q
  have e (i : I) : {z : X i // P i z} ≃ A i :=
    nativeFullRadiusFibreEquiv (D i) (v i).val (v i).property.2.le q (b i)
      (fun z => read i z.1 z.2)
  exact markedUniqueTransfer P e count

/-- The intrinsic positive radius form of the same adapter. This is the
exact conclusion of the physical Stokes test on its native source. -/
theorem c30rTod5_original_unit_count_on_native_radius_pays_exact_subsingleton_native_source_branches
    (D : ∀ i : edgeComponents R.sectionSet, PhysicalReferenceForOneOriginalMark R i)
    (v : ∀ i, ↥(Ioo (0 : ℝ) (D i).a))
    (q : OrbitSpace H.flow H.outside)
    (count : ExistsUnique (fun z : (i : edgeComponents R.sectionSet) ×
      (↥(Ioo (0 : ℝ) (D i).a) × ↥i.val) =>
      z.2.1.val < (v z.1).val ∧ (D z.1).b z.2 = q)) :
    Nonempty ((i : edgeComponents R.sectionSet) × actualSourceBranchFibre (D i) (v i).val q) ∧
    Subsingleton ((i : edgeComponents R.sectionSet) × actualSourceBranchFibre (D i) (v i).val q) := by
  let I := edgeComponents R.sectionSet
  let X (i : I) := ↥(Ioo (0 : ℝ) (D i).a) × ↥i.val
  let P (i : I) (z : X i) : Prop := z.1.val < (v i).val ∧ (D i).b z = q
  let A (i : I) := actualSourceBranchFibre (D i) (v i).val q
  have e (i : I) : {z : X i // P i z} ≃ A i := Equiv.refl (A i)
  exact markedUniqueTransfer P e count

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_original_unit_material_reference_count_pays_exact_subsingleton_native_source_branches
#print axioms EMClassification.Tod4.c30rTod5_original_unit_count_on_native_radius_pays_exact_subsingleton_native_source_branches