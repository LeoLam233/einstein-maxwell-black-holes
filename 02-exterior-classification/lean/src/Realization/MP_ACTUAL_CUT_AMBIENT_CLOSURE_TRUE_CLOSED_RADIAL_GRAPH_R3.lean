import TOD2_REALIZATION_ACTUAL_AFFINE_RADIAL_GRAPH_CLOSURE_IN_OWN_COLLAR_R2
import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_ORIGINAL_ATLAS_TOPOLOGY_R2

/-! The literal ambient closure of the physical MP cut is
exactly the closed half of the same actual affine graph
in a true open room at each labelled puncture. -/
namespace EMClassification.MPCenters
open Set Function Filter TopologicalSpace ConverseGlue KNConverse
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1340000
variable {k:ℕ}

private theorem actual_closure_restricts_to_same_open_germ
    {X:Type*} [TopologicalSpace X] (A U:Set X) (O:IsOpen U) (x:X) (XU:x∈U) :
    x∈closure A↔x∈closure (A∩U) := by
  constructor
  · intro C
    apply mem_closure_iff_frequently.mpr
    have F:=mem_closure_iff_frequently.mp C
    exact (F.and_eventually (O.eventually_mem XU)).mono (fun _ H=>H)
  · intro Q
    exact closure_mono (show A∩U⊆A from inter_subset_left) Q

theorem OriginalMPFiniteCutData.nativeAmbientClosure_is_same_closed_signed_graphed_cut
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (i:Fin k) (τ:ℝ) :
    let e:=B.transitions P
    let S:=exteriorIncl e '' {x:P.actualMPExteriorOpen|D.nativeClock P B x=τ}
    ∃c:ℝ,∀x:MPActualSignedCollar (B.width i),x.2.1.val<D.cutWidth i→
      (collarIncl e i x∈closure S↔0≤x.2.1.val∧x.1=c+D.cutC i*x.2.1.val) := by
  intro e S
  obtain ⟨c,C⟩:=D.exact_ingressing_cut_is_whole_affine_graph P B i τ
  let K:=MPActualSignedCollar (B.width i)
  let f:=collarIncl e i
  let h:=original_collar_openEmbedding e i
  let U: Set K:={x|x.2.1.val<D.cutWidth i}
  let V: Set K:={x|0<x.2.1.val∧x.1=c+D.cutC i*x.2.1.val}
  have O : IsOpen U:=
    isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
  have E : f ⁻¹' S ∩ U=V∩U := by
    change collarIncl e i ⁻¹' (exteriorIncl e '' {x:P.actualMPExteriorOpen|D.nativeClock P B x=τ}) ∩ U=_
    rw [collar_preimage_exterior]
    ext x
    change ((0<x.2.1.val∧D.nativeClock P B ((e i) x)=τ)∧x.2.1.val<D.cutWidth i)↔
      ((0<x.2.1.val∧x.1=c+D.cutC i*x.2.1.val)∧x.2.1.val<D.cutWidth i)
    exact ⟨fun ⟨⟨xp,Y⟩,Y'⟩=>⟨⟨xp,(C x xp Y').mp Y⟩,Y'⟩,
      fun ⟨⟨xp,Y⟩,Y'⟩=>⟨⟨xp,(C x xp Y').mpr Y⟩,Y'⟩⟩
  have VS : closure V={x:K|0≤x.2.1.val∧x.1=c+D.cutC i*x.2.1.val} :=
    original_actual_affine_graph_positive_side_has_closed_radial_graph
      (S:=KNUnitDirection) (-(B.width i)) (B.width i) c (D.cutC i)
  refine ⟨c,fun x X=>?_⟩
  change x∈f ⁻¹' closure S↔x∈{x:K|0≤x.2.1.val∧x.1=c+D.cutC i*x.2.1.val}
  rw [h.isOpenMap.preimage_closure_eq_closure_preimage h.continuous,←VS,
    actual_closure_restricts_to_same_open_germ (f ⁻¹' S) U O x X,
    actual_closure_restricts_to_same_open_germ V U O x X,E]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeAmbientClosure_is_same_closed_signed_graphed_cut
