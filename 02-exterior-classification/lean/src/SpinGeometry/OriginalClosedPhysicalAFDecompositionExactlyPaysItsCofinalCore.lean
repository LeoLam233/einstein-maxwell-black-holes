import C30RSeatSpin.OriginalCofinalCoreExactFiniteCaps
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Compactness.LocallyCompact

/-! Interpret the manuscript's compact part and finite actual AF
products on the same original cut. At one genuine cut inside each
old AF chart, use the closed radial tail, including the identical
physical joining sphere. This convention is equivalent to a
cofinal compact core. The weaker bare open-tail cover field of
ClassificationInput is not used to infer this equivalence's input. -/
namespace EMClassification
open Set Function Metric Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
universe u v
variable {M:Type u} {S:Type v} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem c30r_actual_old_embedded_cut_is_locally_closed
    (H:ClassificationInput (M:=M) (S:=S)) :
    IsLocallyClosed (range H.cut.inclusion) := by
  letI : T2Space M := H.hausdorff
  letI : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace SpaceModel S
  let j:=H.cut.inclusion
  apply isLocallyClosed_iff_isLocallyClosedAt.mpr
  rintro _ ⟨s,rfl⟩
  obtain ⟨K,Kc,sK,_⟩:=exists_compact_subset (x:=s) isOpen_univ (mem_univ s)
  have qOpen:IsOpen (interior K):=isOpen_interior
  have ind : @IsOpen S (TopologicalSpace.induced j inferInstance) (interior K) :=
    H.cut.embedding.isInducing.eq_induced ▸ qOpen
  obtain ⟨U,Uo,Ueq⟩:=isOpen_induced_iff.mp ind
  have jp:j s∈U:=by
    change s∈j ⁻¹' U
    rwa [Ueq]
  apply isLocallyClosedAt_iff_exists_inter_closure_subset.mpr
  refine ⟨U,Uo.mem_nhds jp,?_⟩
  intro q hq
  have jc:IsClosed (j '' K):=(Kc.image H.cut.embedding.continuous).isClosed
  have sub:U∩range j⊆j '' K:=by
    rintro _ ⟨jb,⟨x,rfl⟩⟩
    have loc:x∈interior K:=by
      rw [←Ueq]
      exact jb
    exact ⟨x,interior_subset loc,rfl⟩
  have near:q∈closure (U∩range j):=by
    apply _root_.mem_closure_iff.mpr
    intro V Vo qV
    obtain ⟨y,hy⟩:=(_root_.mem_closure_iff.mp hq.2) (V∩U) (Vo.inter Uo) ⟨qV,hq.1⟩
    exact ⟨y,hy.1.1,hy.1.2,hy.2⟩
  obtain ⟨x,_,eq⟩:=closure_minimal sub jc near
  exact ⟨x,eq⟩

/-- The actual AF site on an embedded old cut is relatively open
in its closure without appealing to compactness of a prior truncation. -/
theorem ClassificationInput.each_true_original_late_AF_tail_is_open_in_the_same_old_closure_without_a_cofinal_core_input
    (H:ClassificationInput (M:=M) (S:=S)) (i:Fin H.endCount)
    (b:ℝ) (left:(H.finiteEnds i).R₀<b) :
    let C:=closure (range H.cut.inclusion)
    IsOpen ((Subtype.val:C→M) ⁻¹' endTail (H.finiteEnds i).ι b) := by
  intro C
  let e:=H.finiteEnds i
  let j:=H.cut.inclusion
  let Q:=e.site ∩ e.cutChartInverse ⁻¹' {x:SpaceModel|b<‖x‖}
  have QO:IsOpen Q:=e.chartInverseSmooth.continuousOn.isOpen_inter_preimage e.site_open
    (isOpen_lt continuous_const continuous_norm)
  have Ind : @IsOpen S (TopologicalSpace.induced j inferInstance) Q :=
    H.cut.embedding.isInducing.eq_induced ▸ QO
  obtain ⟨O,Oo,OQ⟩:=isOpen_induced_iff.mp Ind
  have Uo : IsOpen ((Subtype.val:C→M) ⁻¹' range j) :=
    (c30r_actual_old_embedded_cut_is_locally_closed H).isOpen_preimage_val_closure
  have rep:endTail e.ι b=range j∩O:=by
    ext p
    constructor
    · rintro ⟨y,hy,eq⟩
      have far:e.R₀<‖y‖:=left.trans hy
      have Qy:e.cutChart y∈Q:=⟨e.chartTo far,by
        change b<‖e.cutChartInverse (e.cutChart y)‖
        rw [e.chartLeft far]
        exact hy⟩
      have inO:e.cutChart y∈j ⁻¹' O:=by rwa [OQ]
      have xeq:j (e.cutChart y)=p:=(e.sameCut far).symm.trans eq
      exact ⟨⟨e.cutChart y,xeq⟩,xeq ▸ inO⟩
    · rintro ⟨⟨x,hx⟩,hp⟩
      have q:x∈Q:=by
        rw [←OQ]
        change j x∈O
        rwa [hx]
      let y:=e.cutChartInverse x
      have far:b<‖y‖:=q.2
      refine ⟨y,far,?_⟩
      rw [e.sameCut (left.trans far),Function.comp_apply,e.chartRight q.1]
      exact hx
  rw [rep,preimage_inter]
  exact Uo.inter (Oo.preimage continuous_subtype_val)

def ClassificationInput.HasOneOriginalClosedPhysicalAFDecomposition
    (H:ClassificationInput (M:=M) (S:=S)) : Prop :=
    ∃ (a:Fin H.endCount→ℝ) (K:Set M),
      (∀i,(H.finiteEnds i).R₀<a i) ∧ IsCompact K ∧
      closure (range H.cut.inclusion) =
        K ∪ ⋃i,(H.finiteEnds i).ι '' {x:SpaceModel|a i≤‖x‖}

theorem ClassificationInput.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core
    (H:ClassificationInput (M:=M) (S:=S)) :
    H.HasOneOriginalClosedPhysicalAFDecomposition ↔ H.OriginalMarkedCofinalCore := by
  letI : T2Space M := H.hausdorff
  let C := closure (range H.cut.inclusion)
  constructor
  · rintro ⟨a,K,after,cK,cover⟩
    let b:=fun i=>a i+1
    have ba (i:Fin H.endCount):a i<b i:=lt_add_one _
    have left(i:Fin H.endCount):(H.finiteEnds i).R₀<b i:=(after i).trans (ba i)
    let N:=⋃i,endTail (H.finiteEnds i).ι (b i)
    let A:=fun i=>(H.finiteEnds i).ι '' {x:SpaceModel|a i≤‖x‖ ∧ ‖x‖≤b i}
    have aComp(i:Fin H.endCount):IsCompact (A i):=
      (H.other_end_actualAFAnnulus_compactImages (H.finiteEnds i) (B:=b i) (after i)).2.1
    have ambientComp:IsCompact (K∪⋃i,A i):=cK.union (isCompact_iUnion aComp)
    have Uo:IsOpen ((Subtype.val:C→M) ⁻¹' N):=by
      simp only [N,preimage_iUnion]
      exact isOpen_iUnion (fun i=>H.each_true_original_late_AF_tail_is_open_in_the_same_old_closure_without_a_cofinal_core_input i (b i) (left i))
    obtain ⟨U,Uopen,Ueq⟩:=isOpen_induced_iff.mp Uo
    have eq:C \ N=C∩Uᶜ := by
      ext x
      constructor
      · rintro ⟨cx,hn⟩
        refine ⟨cx,fun h=>hn ?_⟩
        have q:(⟨x,cx⟩:C)∈(Subtype.val:C→M) ⁻¹' N:=by
          rw [←Ueq]
          exact h
        exact q
      · rintro ⟨cx,hu⟩
        refine ⟨cx,fun h=>hu ?_⟩
        have q:(⟨x,cx⟩:C)∈(Subtype.val:C→M) ⁻¹' U:=by
          rw [Ueq]
          exact h
        exact q
    have closed:IsClosed (C \ N) := eq.symm ▸ isClosed_closure.inter Uopen.isClosed_compl
    have sub:C \ N⊆K∪⋃i,A i:=by
      intro p hp
      have c:p∈K∪⋃i,(H.finiteEnds i).ι '' {x:SpaceModel|a i≤‖x‖}:=cover ▸ hp.1
      rcases c with pk|all
      · exact Or.inl pk
      · obtain ⟨i,x,hx,rel⟩:=mem_iUnion.mp all
        have xb:‖x‖≤b i:=le_of_not_gt (fun hi=>hp.2 (mem_iUnion.mpr ⟨i,x,hi,rel⟩))
        exact Or.inr (mem_iUnion.mpr ⟨i,x,⟨hx,xb⟩,rel⟩)
    exact ⟨b,left,ambientComp.of_isClosed_subset closed sub⟩
  · rintro ⟨a,left,comp⟩
    let N:=⋃i,endTail (H.finiteEnds i).ι (a i)
    refine ⟨a,C \ N,left,comp,?_⟩
    ext p
    constructor
    · intro hp
      by_cases hi:p∈N
      · obtain ⟨i,x,xt,eq⟩:=mem_iUnion.mp hi
        have cut : a i≤‖x‖ := (show a i<‖x‖ from xt).le
        exact Or.inr (mem_iUnion.mpr ⟨i,x,cut,eq⟩)
      · exact Or.inl ⟨hp,hi⟩
    · rintro (⟨hp,_⟩|w)
      · exact hp
      · obtain ⟨i,x,hx,eq⟩:=mem_iUnion.mp w
        let e:=H.finiteEnds i
        have far:e.R₀<‖x‖:=(left i).trans_le hx
        exact subset_closure ⟨e.cutChart x,(e.sameCut far).symm.trans eq⟩

#print axioms ClassificationInput.each_true_original_late_AF_tail_is_open_in_the_same_old_closure_without_a_cofinal_core_input
#print axioms ClassificationInput.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core
end
end EMClassification
