import C30RSeatSpin.OriginalPhysicalTwoNativeClosedDiskRoomsGlueOnTheirOneMarkedPhysicalIntervalAndRetainExactlyTheUnsharedPerimeterR2
import C30RSeatSpin.OriginalPhysicalEveryEmbeddedGenuineCompactRimIntervalOmitsATruePointOnThatSameCircleR2

/-! Native disk attachment in the form used by the finite tree:
the original disk charts only have to regard the same shared interval
as part of their actual perimeters. Its open part disappears on gluing;
all remaining marked points, including its endpoints, are preserved. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

def actualNativeOpenRimSeam
    {X : Type*} [TopologicalSpace X] {P Q : Set X}
    (S : actualNativeAngularDiameter≃ₜ ↥(P∩Q : Set X)) : Set X :=
  (P∩Q) \ actualNativeSeamEndpoints S

private theorem an_actual_nondegenerate_native_arc_in_a_disk_rim_omits_one_of_its_own_marked_points
    {X : Type*} [TopologicalSpace X] {P : Set X}
    (E : ActualAngularClosedDisk≃ₜ P)
    (arc : actualNativeAngularDiameter→P) (ac : Continuous arc) (ai : Injective arc)
    (onRim : ∀t,(E.symm (arc t)).val∈ActualAngularDiskRim) :
    ∃r : ActualAngularDiskRim,∀t,(E (native_actual_rim_in_disk r)).val≠(arc t).val := by
  let F (t : actualNativeAngularDiameter) : ActualAngularDiskRim := ⟨(E.symm (arc t)).val,onRim t⟩
  have Fc : Continuous F :=
    (continuous_subtype_val.comp (E.symm.continuous.comp ac)).subtype_mk _
  have Fi : Injective F := fun x y h=>ai (E.symm.injective
    (Subtype.ext (congrArg (fun z : ActualAngularDiskRim=>z.val) h)))
  obtain ⟨r,miss⟩ :=
    every_actual_continuous_injective_nondegenerate_closed_interval_in_the_round_rim_has_a_missing_physical_point
      (show (-1:ℝ)<1 by norm_num) F Fc Fi
  refine ⟨r,fun t same=>miss ⟨t,?_⟩⟩
  have eq : E (native_actual_rim_in_disk r)=arc t := Subtype.ext same
  have p : native_actual_rim_in_disk r=E.symm (arc t) := by rw [←eq,E.symm_apply_apply]
  exact Subtype.ext (congrArg Subtype.val p).symm

theorem two_actual_closed_native_disks_with_their_common_intrinsic_marked_rim_interval_glue_to_one_disk_removing_only_its_open_seam
    {X : Type*} [TopologicalSpace X] [T2Space X] {P Q : Set X}
    (E₀ : ActualAngularClosedDisk≃ₜ P) (E₁ : ActualAngularClosedDisk≃ₜ Q)
    (S : actualNativeAngularDiameter≃ₜ ↥(P∩Q : Set X))
    (edge : P∩Q⊆actualNativeDiskRimInCarrier E₀∩actualNativeDiskRimInCarrier E₁) :
    ∃ E : ActualAngularClosedDisk≃ₜ ↥(P∪Q : Set X),
      actualNativeDiskRimInCarrier E=
        (actualNativeDiskRimInCarrier E₀∪actualNativeDiskRimInCarrier E₁) \ actualNativeOpenRimSeam S := by
  let r₀ (t : actualNativeAngularDiameter) : P := ⟨(S t).val,(S t).property.1⟩
  let r₁ (t : actualNativeAngularDiameter) : Q := ⟨(S t).val,(S t).property.2⟩
  have c₀ : Continuous r₀ := (continuous_subtype_val.comp S.continuous).subtype_mk _
  have c₁ : Continuous r₁ := (continuous_subtype_val.comp S.continuous).subtype_mk _
  have i₀ : Injective r₀ := fun x y e=>S.injective (Subtype.ext (congrArg (fun z : ↥P=>z.val) e))
  have i₁ : Injective r₁ := fun x y e=>S.injective (Subtype.ext (congrArg (fun z : ↥Q=>z.val) e))
  have rim₀ (t : actualNativeAngularDiameter) : (E₀.symm (r₀ t)).val∈ActualAngularDiskRim := by
    apply (actualOriginalDiskRim_mem_iff E₀ _).1
    rw [E₀.apply_symm_apply]
    exact (edge (S t).property).1
  have rim₁ (t : actualNativeAngularDiameter) : (E₁.symm (r₁ t)).val∈ActualAngularDiskRim := by
    apply (actualOriginalDiskRim_mem_iff E₁ _).1
    rw [E₁.apply_symm_apply]
    exact (edge (S t).property).2
  obtain ⟨L,lSeam,lRim⟩ := the_given_actual_disk_can_put_its_proper_true_rim_arc_on_the_marked_diameter_exactly
    E₀ (Or.inl rfl) r₀ c₀ i₀ rim₀
    (an_actual_nondegenerate_native_arc_in_a_disk_rim_omits_one_of_its_own_marked_points E₀ r₀ c₀ i₀ rim₀)
  obtain ⟨R,rSeam,rRim⟩ := the_given_actual_disk_can_put_its_proper_true_rim_arc_on_the_marked_diameter_exactly
    E₁ (Or.inr rfl) r₁ c₁ i₁ rim₁
    (an_actual_nondegenerate_native_arc_in_a_disk_rim_omits_one_of_its_own_marked_points E₁ r₁ c₁ i₁ rim₁)
  obtain ⟨E,rim⟩ := the_actual_union_of_the_two_native_aligned_half_disks_is_a_disk_whose_rim_drops_exactly_the_open_physical_seam
    E₀ E₁ S L R (fun t=>congrArg (fun z : ↥P=>z.val) (lSeam t))
    (fun t=>congrArg (fun z : ↥Q=>z.val) (rSeam t)) lRim rRim
  have A₀ : actualNativeDiskRimInCarrier E₀⊆P := by
    rintro _ ⟨k,rfl⟩
    exact (E₀ _).property
  have A₁ : actualNativeDiskRimInCarrier E₁⊆Q := by
    rintro _ ⟨k,rfl⟩
    exact (E₁ _).property
  have tip : actualNativeSeamEndpoints S⊆P∩Q := by
    rintro _ (rfl|rfl)
    · exact (S ⟨-1,le_rfl,by norm_num⟩).property
    · exact (S ⟨1,by norm_num,le_rfl⟩).property
  have boundaryEq : ((actualNativeDiskRimInCarrier E₀\Q)∪(actualNativeDiskRimInCarrier E₁\P))∪
      actualNativeSeamEndpoints S =
      (actualNativeDiskRimInCarrier E₀∪actualNativeDiskRimInCarrier E₁) \ actualNativeOpenRimSeam S := by
    ext x
    constructor
    · rintro ((⟨in₀,no⟩|⟨in₁,no⟩)|ed)
      · exact ⟨Or.inl in₀,fun h=>no h.1.2⟩
      · exact ⟨Or.inr in₁,fun h=>no h.1.1⟩
      · exact ⟨Or.inl (edge (tip ed)).1,fun h=>h.2 ed⟩
    · rintro ⟨inside,off⟩
      by_cases inBoth : x∈P∩Q
      · by_cases ed : x∈actualNativeSeamEndpoints S
        · exact Or.inr ed
        · exact (off ⟨inBoth,ed⟩).elim
      · rcases inside with l|r
        · exact Or.inl (Or.inl ⟨l,fun h=>inBoth ⟨A₀ l,h⟩⟩)
        · exact Or.inl (Or.inr ⟨r,fun h=>inBoth ⟨h,A₁ r⟩⟩)
  refine ⟨E,?_⟩
  rw [←boundaryEq]
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact (rim (native_actual_rim_in_disk j)).1 j.property
  · intro h
    have place : x∈P∪Q := by
      rcases h with (l|r)|ed
      · exact Or.inl (A₀ l.1)
      · exact Or.inr (A₁ r.1)
      · exact Or.inl (tip ed).1
    let y := E.symm ⟨x,place⟩
    have eq : (E y).val=x := congrArg Subtype.val (E.apply_symm_apply _)
    have yr := (rim y).2 (eq.symm ▸ h)
    let j : ActualAngularDiskRim := ⟨y.val,yr⟩
    have ye : native_actual_rim_in_disk j=y := Subtype.ext rfl
    exact ⟨j,(congrArg (fun z : ActualAngularClosedDisk=>(E z).val) ye).trans eq⟩

#print axioms two_actual_closed_native_disks_with_their_common_intrinsic_marked_rim_interval_glue_to_one_disk_removing_only_its_open_seam
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
