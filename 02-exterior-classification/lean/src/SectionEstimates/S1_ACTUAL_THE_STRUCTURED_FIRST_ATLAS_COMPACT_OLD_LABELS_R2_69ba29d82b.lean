import TOD4_TOD5_S1_ACTUAL_ONE_RAW_SELECTED_LABEL_PAYS_ITS_STRUCTURED_LARGE_NATIVE_CATALOGUE_ENTRY_WITH_THE_TRUE_FUTURE_COLUMN
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABELLED_WEAK_SUPPORT_IS_CLOSED_COMPACT_AND_READS_THE_OLD_CUT_R2

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section

/-- These are the original compact old labels written into the same
first physical copy, and the interior genuinely selected DOC of
that very copy. Keep the underlying carrier fixed across the atlas. -/
abbrev actualS1RetainedCopySet {L X : Type*}
    (Q : Set X) (K C : Set L) (f : K→X) : Set Q :=
    Subtype.val ⁻¹' (f '' (Subtype.val ⁻¹' C))

abbrev actualS1VisibleCopySet {L X : Type*} [TopologicalSpace L]
    (Q : Set X) (K I : Set L) (f : K→X) : Set Q :=
    Subtype.val ⁻¹' (Q∩f '' (Subtype.val ⁻¹' (interior K∩I)))

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 3600000 in
/-- The first true temporal atlas makes one genuine catalogue of
large exact rectangles on the original compact label set. The
uniform short working clock is chosen after those products;
each receiving product retains its own true smooth future column. -/
theorem ClassificationInput.actualS1_structured_physical_first_atlas_constructs_the_native_catalogue_and_one_clock
    (H : ClassificationInput (M:=M) (S:=S))
    (K C : Set (ActualS1OriginalLabel H)) (CC : IsCompact C) (CI : C⊆interior K)
    (f : K→M) (FE : IsClosedEmbedding f) (Q : Set M) (Qo : IsOpen Q)
    (CQ : f '' (Subtype.val ⁻¹' C)⊆Q) (π : M→M) (πC : ContinuousOn π Q)
    (back : ∀ z : K,f z∈Q→π (f z)=z.val.point)
    (τ : Q→ℝ) (V : (x : M)→TVec x)
    (J : Finset (actualS1RetainedCopySet Q K C f))
    (A : actualS1RetainedCopySet Q K C f→OpenPartialHomeomorph Q M)
    (p : actualS1RetainedCopySet Q K C f→M)
    (U : actualS1RetainedCopySet Q K C f→Set Q)
    (cov : actualS1RetainedCopySet Q K C f⊆⋃ i∈J,U i)
    (room : ∀ i∈J,IsOpen (U i)∧U i⊆(A i).source∧
      EqOn (π∘(Subtype.val : Q→M)) (A i) (A i).source∧
      MapsTo (π∘(Subtype.val : Q→M)) (U i) (extChartAt STModel (p i)).source)
    (sm : ∀ i∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(A i).symm) ((A i) '' U i))
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (fut : ∀ x∈Q,FutureTimelike H.g H.timeDirection (π x) (V (π x)))
    (margin : ∀ i∈J,∀ x∈U i,∀ v : SpaceTimeModel,
      let e := extChartAt STModel (p i)
      let z := e (π x.val)
      chartB (H.actualS1AuxiliaryWrittenMetric V (p i)) z v v=1 →
      chartB (coordTensor H.g (p i)) z v v≤0 →
      chartB (coordTensor H.g (p i)) z v (writtenTime V (p i) z)≤0 →
      (1/2:ℝ)≤fderiv ℝ (τ∘(A i).symm∘e.symm) z v) :
    let B := actualS1RetainedCopySet Q K C f
    let D := actualS1VisibleCopySet Q K {z : ActualS1OriginalLabel H|z.point∈H.outside} f
    ∃ F : ∀ x : B,ActualS1TrueFirstCatalogueEntry H (π∘(Subtype.val : Q→M)) τ V D x.val,
      ∃ δ>0,∀ x : B,∃ (i : B) (y : SpaceModel),
        let R := (F i).box
        y∈R.V∧R.F (τ x.val,y)=x.val∧τ x.val∈Icc (R.lo y) (R.hi y)∧
          Icc (τ x.val-δ) (τ x.val+δ)⊆Ioo (R.a-2*R.d) (R.a+2*R.d) := by
  classical
  intro B D
  have CK : C⊆K := CI.trans interior_subset
  let j (x : C) : K := ⟨x.val,CK x.property⟩
  have jC : Continuous j := continuous_subtype_val.subtype_mk _
  have jQ (x : C) : f (j x)∈Q := CQ ⟨j x,x.property,rfl⟩
  let u (x : C) : Q := ⟨f (j x),jQ x⟩
  have UC : Continuous u := (FE.continuous.comp jC).subtype_mk _
  have BR : B=range u := by
    ext x
    constructor
    · rintro ⟨z,Z,eq⟩
      exact ⟨⟨z.val,Z⟩,Subtype.ext eq⟩
    · rintro ⟨z,rfl⟩
      exact ⟨j z,z.property,rfl⟩
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp CC
  have BC : IsCompact B := BR.symm ▸ isCompact_range UC
  have Bvis (x : Q) (X : x∈B) : x∈closure D := by
    obtain ⟨k,kC,Fx⟩ : ∃ k : K,k.val∈C∧f k=x.val := X
    have kQ : f k∈Q := Fx.symm ▸ x.property
    have contact := H.actualS1_every_original_retained_copy_label_is_in_the_closure_of_its_own_open_copied_exterior
      K f FE.continuous Q Qo k (CI kC) kQ
    rw [Fx] at contact
    apply mem_closure_iff_nhds.mpr
    intro W W₀
    rw [nhds_subtype_eq_comap] at W₀
    obtain ⟨O,O₀,WO⟩ := mem_comap.mp W₀
    obtain ⟨z,Z,ZD⟩ := mem_closure_iff_nhds.mp contact O O₀
    exact ⟨⟨z,ZD.1⟩,WO Z,ZD⟩
  have entry (x : B) : Nonempty (ActualS1TrueFirstCatalogueEntry H (π∘(Subtype.val : Q→M)) τ V D x.val) := by
    obtain ⟨k,kC,Fx⟩ : ∃ k : K,k.val∈C∧f k=x.val.val := x.property
    have kQ : f k∈Q := Fx.symm ▸ x.val.property
    have xeq : (⟨f k,kQ⟩ : Q)=x.val := Subtype.ext Fx
    obtain ⟨i,I⟩ := mem_iUnion.mp (cov x.property)
    obtain ⟨iJ,iU⟩ := mem_iUnion.mp I
    obtain ⟨Uo,US,same,src⟩ := room i iJ
    have start : (⟨f k,kQ⟩ : Q)∈U i := xeq.symm ▸ iU
    rw [←xeq]
    exact H.actualS1_one_raw_retained_copy_label_pays_its_large_exact_native_catalogue_entry
      K f FE.isEmbedding Q Qo π πC back k (CI kC) kQ τ V (A i) (p i) (U i) Uo US same src
      (sm i iJ) VS (fun z _=>fut z.val z.property) start (margin i iJ)
  let F (x : B) := Classical.choice (entry x)
  let G (x : B) := (F x).box
  have cover : B⊆⋃ i : B,(G i).F '' (Ioo ((G i).a-(G i).d) ((G i).a+(G i).d) ×ˢ (G i).V) :=
    fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,(F ⟨x,X⟩).old⟩
  obtain ⟨δ,δ₀,A⟩ := actualS1_finitely_many_large_exact_clock_rectangles_allow_one_short_radius_and_a_same_root_anchor_at_every_original_old_point
    D B BC Bvis τ G cover
  refine ⟨F,δ,δ₀,?_⟩
  intro x
  obtain ⟨i,y,Y,xy,interval,price,_⟩ := A x.val x.property
  exact ⟨i,y,Y,xy,interval,price⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_structured_physical_first_atlas_constructs_the_native_catalogue_and_one_clock
