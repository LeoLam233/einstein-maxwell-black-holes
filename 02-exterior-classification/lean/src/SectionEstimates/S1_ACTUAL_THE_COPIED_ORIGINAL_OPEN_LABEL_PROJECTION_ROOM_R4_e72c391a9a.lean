import TOD4_TOD5_S1_ACTUAL_RAW_C30R_SEPARATED_COMPACT_THICKENING_HAS_TRUE_LOCAL_PROJECTION_CHARTS_AND_THE_SAME_ORIGINAL_MARKINGS_R4
import TOD6_HORIZON_ACTUAL_SEPARATED_WINDOW_PROJECTION_READBACK
import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3

open Set Filter Function Topology
open scoped Topology
namespace EMClassification
open Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M]

set_option maxHeartbeats 2800000 in
/-- In the original thickening, the selected open DOC is
locally precisely the inverse image of the actual physical
side of its own label. Equality through the true inverse is
necessary here; ambient membership in the entire DOC would
incorrectly include a second branch with the same corner point. -/
theorem actualS1_copied_original_open_exterior_reads_its_own_physical_side_in_a_true_label_projection_room
    (D V S : Set M) (Vo : IsOpen V) (So : IsOpen S) (SD : S⊆D) :
    let T := closure S∩V
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels D)
    let W : Set L := OriginalExteriorSideGerm.sideWindow V S
    ∀ (h : T≃ₜ W) (_read : ∀ z : W,(h.symm z).val=z.val.point)
      (K : Set L) (f : K→M) (_FE : IsEmbedding f)
      (Q : Set M) (_Qo : IsOpen Q) (π : M→M) (_πC : ContinuousOn π Q)
      (_back : ∀ z : K,f z∈Q→π (f z)=z.val.point)
      (e : OpenPartialHomeomorph M M) (_same : EqOn π e e.source)
      (k : K) (_kI : k.val∈interior K) (_kW : k.val∈W) (_kQ : f k∈Q) (_kE : f k∈e.source),
    let D₀ := Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈D}))
    ∀ᶠ x in 𝓝 (f k),x∈e.source∩Q ∧ (x∈D₀ ↔ π x∈S) := by
  intro T L W h read K f FE Q Qo π πC back e same k kI kW kQ kE D₀
  have Wo : IsOpen W := OriginalExteriorSideGerm.isOpen_side_window V S Vo So
  obtain ⟨A,Ao,AR⟩ := FE.isInducing.isOpen_iff.mp (Wo.preimage (continuous_subtype_val : Continuous (Subtype.val : K→L)))
  have kA : f k∈A := by
    change k∈f ⁻¹' A
    rw [AR]
    exact kW
  have Nw : IsOpen (f ⁻¹' (e.source∩Q)) := (e.open_source.inter Qo).preimage FE.continuous
  obtain ⟨N',N'o,E'⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp Nw
  let N := interior K∩N'
  have No : IsOpen N := isOpen_interior.inter N'o
  have kN : k.val∈N := ⟨kI,by change k∈Subtype.val ⁻¹' N'; rw [E']; exact ⟨kE,kQ⟩⟩
  let l : W := ⟨k.val,kW⟩
  let t := h.symm l
  have tK : t.val=k.val.point := read l
  have hK : (h t).val=k.val := congrArg Subtype.val (h.apply_symm_apply l)
  have c : Continuous (fun z : T=>(h z).val) := continuous_subtype_val.comp h.continuous
  have O : (fun z : T=>(h z).val) ⁻¹' N∈𝓝 t :=
    c.continuousAt.tendsto (No.mem_nhds (hK.symm ▸ kN))
  rw [nhds_subtype_eq_comap] at O
  obtain ⟨U,Un,Ur⟩ := mem_comap.mp O
  have E : U∩V∈𝓝 (π (f k)) := by
    rw [back k kQ,←tK]
    exact inter_mem Un (Vo.mem_nhds t.property.2)
  filter_upwards [e.open_source.eventually_mem kE,Qo.eventually_mem kQ,Ao.eventually_mem kA,
    (πC.continuousAt (Qo.mem_nhds kQ)).tendsto.eventually E] with x xE xQ xA R
  refine ⟨⟨xE,xQ⟩,?_⟩
  constructor
  · rintro ⟨_,⟨y,Y,Yx⟩⟩
    have YW : y.val∈W := by
      change y∈Subtype.val ⁻¹' W
      rw [←AR]
      change f y∈A
      rwa [Yx]
    have NG := original_exterior_interior_all_label_filters_are_actual_nhds D y.val Y.2
    have s : S∈y.val.germ := YW.2
    rw [NG] at s
    rw [←Yx,back y (Yx.symm ▸ xQ)]
    exact mem_of_mem_nhds s
  · intro X
    let z : T := ⟨π x,subset_closure X,R.2⟩
    have Z : z.val∈U := R.1
    have H : (h z).val∈N := Ur Z
    let y : K := ⟨(h z).val,interior_subset H.1⟩
    have YEQ : y.val.point=π x := by
      have H' := read (h z)
      rw [h.symm_apply_apply] at H'
      exact H'.symm
    have YW : f y∈e.source∩Q := by
      have X' : y∈Subtype.val ⁻¹' N' := H.2
      rwa [E'] at X'
    have E₀ : f y=x := e.injOn YW.1 xE (by rw [←same YW.1,←same xE,back y YW.2,YEQ])
    have DY : y.val.point∈D := by rw [YEQ]; exact SD X
    exact ⟨xQ,⟨y,⟨H.1,DY⟩,E₀⟩⟩

end
end EMClassification
#print axioms EMClassification.actualS1_copied_original_open_exterior_reads_its_own_physical_side_in_a_true_label_projection_room

