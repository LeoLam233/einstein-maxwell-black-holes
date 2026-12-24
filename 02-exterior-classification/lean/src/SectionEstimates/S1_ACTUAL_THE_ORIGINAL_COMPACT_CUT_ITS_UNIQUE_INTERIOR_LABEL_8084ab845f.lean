import TOD4_TOD5_S1_ACTUAL_ONE_REAL_POSITIVE_VISIBLE_VERTICAL_PAYS_ITS_OWN_CANONICAL_SELECTED_WEAK_SUPPORT_R4

/-! Before building the short screen choose one genuine open buffer in
the first source, excluding the image of the old compact label carrier's
boundary. Any closure point of the copied exterior there has exactly its
own interior original label, including weak endpoint contacts. -/
namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 1750000 in
theorem actualS1_one_open_buffer_about_the_original_retained_cut_reads_every_returning_contact_as_its_unique_original_interior_label
    {L X : Type*} [TopologicalSpace L] [TopologicalSpace X]
    (K C : Set L) (KC : C⊆interior K) (f : K→X) (FE : IsClosedEmbedding f)
    (Q : Set X) (Qo : IsOpen Q) (Cf : f '' (Subtype.val ⁻¹' C)⊆Q)
    (D : Set X) (DF : D⊆range f) :
    ∃ B : Set X,IsOpen B∧f '' (Subtype.val ⁻¹' C)⊆B∧B⊆Q∧
      ∀ x∈B∩closure D,∃! k : K,f k=x∧k.val∈interior K := by
  let E : Set K := Subtype.val ⁻¹' (interior K)ᶜ
  have EC : IsClosed E := isOpen_interior.isClosed_compl.preimage continuous_subtype_val
  let A := f '' E
  have AC : IsClosed A := FE.isClosedMap E EC
  let B := Q∩Aᶜ
  have BO : IsOpen B := Qo.inter AC.isOpen_compl
  have CB : f '' (Subtype.val ⁻¹' C)⊆B := by
    rintro x ⟨y,Y,rfl⟩
    refine ⟨Cf ⟨y,Y,rfl⟩,?_⟩
    rintro ⟨z,Z,T⟩
    have eq := FE.isEmbedding.injective T
    exact Z (eq.symm ▸ KC Y)
  have RF : closure D⊆range f := closure_minimal DF FE.isClosed_range
  refine ⟨B,BO,CB,inter_subset_left,?_⟩
  intro x X
  obtain ⟨k,Kx⟩ := RF X.2
  have Ki : k.val∈interior K := by
    by_contra N
    exact X.1.2 ⟨k,N,Kx⟩
  exact ⟨k,⟨Kx,Ki⟩,fun q Q=>FE.isEmbedding.injective (Q.1.trans Kx.symm)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_open_buffer_about_the_original_retained_cut_reads_every_returning_contact_as_its_unique_original_interior_label
