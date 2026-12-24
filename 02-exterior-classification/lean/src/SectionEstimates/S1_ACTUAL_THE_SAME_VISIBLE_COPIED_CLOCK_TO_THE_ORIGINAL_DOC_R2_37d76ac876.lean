import TOD4_TOD5_S1_ACTUAL_THE_FIRST_COPIED_OPEN_EXTERIOR_PROJECTS_AS_ONE_TRUE_OPEN_EMBEDDING_INTO_THE_ORIGINAL_DOC_R3
import TOD4_TOD5_S1_ACTUAL_THE_REAL_VISIBLE_OPEN_BAND_IS_READ_BY_THE_ACTUAL_SHORT_SECTION_AND_THE_SAME_ORIGINAL_CLOCK_R4

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

/-- Use a genuine original visible projection to read the
same new clock on one open physical DOC band. Its value,
sign and zero set are literally transported by the inverse
of the same labelled copy, not by a choice of an ambient
lift at each spacetime event. -/
theorem actualS1_a_genuine_open_visible_projection_descends_the_same_new_clock_and_signs
    {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [Nonempty X]
    (π : X→D) (πE : IsOpenEmbedding π)
    (B : Set X) (BO : IsOpen B) (h : X→ℝ) (hC : ContinuousOn h B) :
    ∃ (W : Set D) (d : D→ℝ),IsOpen W∧W=π '' B∧ContinuousOn d W∧
      (∀ x∈B,d (π x)=h x)∧
      W∩{z|d z<0}=π '' (B∩{x|h x<0}) ∧
      W∩{z|0<d z}=π '' (B∩{x|0<h x}) ∧
      W∩{z|d z=0}=π '' (B∩{x|h x=0}) := by
  let e := πE.toOpenPartialHomeomorph π
  let W := π '' B
  let d := h∘e.symm
  have source : e.source=univ := πE.toOpenPartialHomeomorph_source
  have P (x : X) : e x=π x := congrFun (πE.toOpenPartialHomeomorph_apply π) x
  have inv (x : X) : e.symm (π x)=x := by rw [←P]; exact e.left_inv (source.symm ▸ mem_univ x)
  have wt : W⊆e.target := by
    rintro _ ⟨x,_,rfl⟩
    rw [←P]
    exact e.map_source (source.symm ▸ mem_univ x)
  have map : MapsTo e.symm W B := by
    rintro _ ⟨x,X,rfl⟩
    rwa [inv]
  have dC : ContinuousOn d W := hC.comp (e.continuousOn_symm.mono wt) map
  have read (x : X) : d (π x)=h x := by change h (e.symm (π x))=h x; rw [inv]
  refine ⟨W,d,πE.isOpenMap B BO,rfl,dC,fun x _=>read x,?_⟩
  have S (P : ℝ→Prop) : W∩{z|P (d z)}=π '' (B∩{x|P (h x)}) := by
    ext z
    constructor
    · rintro ⟨⟨x,X,rfl⟩,A⟩
      refine ⟨x,⟨X,?_⟩,rfl⟩
      change P (h x)
      rw [←read x]
      exact A
    · rintro ⟨x,⟨X,A⟩,rfl⟩
      refine ⟨⟨x,X,rfl⟩,?_⟩
      change P (d (π x))
      rw [read x]
      exact A
  exact ⟨S (fun a=>a<0),S (fun a=>0<a),S (fun a=>a=0)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_a_genuine_open_visible_projection_descends_the_same_new_clock_and_signs
