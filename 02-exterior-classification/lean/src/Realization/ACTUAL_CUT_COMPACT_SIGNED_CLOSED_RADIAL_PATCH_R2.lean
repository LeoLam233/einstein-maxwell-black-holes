import TOD2_REALIZATION_ACTUAL_CUT_CLOSED_RADIAL_GRAPH_LOCAL_OPEN_EMBEDDING_R4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_PRODUCT_COMPACT_CLOCK_SLAB_R2

/-! Compact *closed* cut patches descend from the one original
closed graph. The original signed collar point, root and time
are retained in both directions. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace Metric KNConverse
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1170000

theorem original_actual_unit_sphere_is_compact : CompactSpace KNUnitDirection :=
  kn_actual_unit_direction_true_compact_space

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [CompactSpace S]

theorem original_actual_cut_closed_radial_patch_compact_in_its_same_signed_collar
    (lo hi b W w c a:ℝ) (hlo:lo<b) (hhi:b+W≤hi) (hw:w<W)
    (f:(ℝ×Ioo lo hi×S)→M) (F:Continuous f) (D:Set M)
    (E:∀x:(ℝ×Ioo lo hi×S),x.2.1.val<b+W→
      (f x∈D↔b≤x.2.1.val∧x.1=c+a*(x.2.1.val-b))) :
    ∃C:Set M,IsCompact C∧C⊆D∧
      (∀x:(ℝ×Ioo lo hi×S),f x∈D→x.2.1.val≤b+w→f x∈C) := by
  let Q:=Icc (0:ℝ) w
  let _ : CompactSpace Q:=isCompact_iff_compactSpace.mp isCompact_Icc
  let j:=fun z:Q×S=>
    originalRootRadialGraph (S:=S) lo hi b W c a hlo hhi
      (⟨⟨z.1.val,z.1.property.1⟩,z.1.property.2.trans_lt hw⟩,z.2)
  have jc : Continuous j:=by
    have C:Continuous (fun z:Q×S=>z.1.val):=continuous_subtype_val.comp continuous_fst
    exact (continuous_const.add (continuous_const.mul C)).prodMk
      (((continuous_const.add C).subtype_mk _).prodMk continuous_snd)
  refine ⟨range (f∘j),isCompact_range (F.comp jc),?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    have H : (j z).2.1.val<b+W:=add_lt_add_right (z.1.property.2.trans_lt hw) _
    apply (E (j z) H).mpr
    change b≤b+z.1.val∧c+a*z.1.val=c+a*((b+z.1.val)-b)
    constructor
    · exact le_add_of_nonneg_right z.1.property.1
    · rw [add_sub_cancel_left]
  · intro x X U
    have U₀ : x.2.1.val<b+W:=U.trans_lt (add_lt_add_right hw _)
    obtain ⟨l,t⟩:=(E x U₀).mp X
    have L : x.2.1.val-b≤w:=by linarith only [U]
    let r:Q:=⟨x.2.1.val-b,sub_nonneg.mpr l,L⟩
    refine ⟨(r,x.2.2),congrArg f ?_⟩
    apply Prod.ext t.symm
    exact Prod.ext (Subtype.ext (show b+(x.2.1.val-b)=x.2.1.val by ring)) rfl

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_unit_sphere_is_compact
#print axioms EMClassification.ConverseGlue.original_actual_cut_closed_radial_patch_compact_in_its_same_signed_collar
