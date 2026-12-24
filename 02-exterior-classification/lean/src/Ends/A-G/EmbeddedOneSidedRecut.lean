import C30RSeatEndsWholeSeparatedSourceCollar
import C30RSeatEndsTrueRecutContinuity
open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- Over a whole compact native angular component an actual positive time
graph is embedded in its own true spacetime once the original marks are
injective. All negative extensions of the height are irrelevant. Local
injectivity comes from its actual four-dimensional tube and the radial and
angular coordinates kept by the graph, not from any map to the orbit space. -/
theorem a_compact_native_positive_graph_with_distinct_real_boundary_marks_and_its_own_spacetime_inverses_embeds_one_whole_closed_source_shelf
    {C M:Type*}[TopologicalSpace C][CompactSpace C][TopologicalSpace M][T2Space M]
    (J:ℝ×(ℝ×C)→M)(h:ℝ×C→ℝ)(q:C→M)(marks:Injective q)
    (edge:∀y,J (0,(h (0,y),y))=q y)
    (hc:∀y:C,ContinuousWithinAt h (Ici (0:ℝ)×ˢ(univ:Set C)) (0,y))
    (ε:ℝ)(ep:0<ε)(hp:∀z:ℝ×C,0<z.1→z.1<ε→ContinuousAt h z)
    (native:∀y:C,let w:=((0:ℝ),(h (0,y),y))
      ∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,w∈G.source ∧ J=ᶠ[𝓝 w]G):
    ∃δ:ℝ,∃short:δ∈Ioo (0:ℝ) ε,
       let S:=fun z:↥(Icc (0:ℝ) δ)×C=>J (z.1.val,(h (z.1.val,z.2),z.2))
       Topology.IsClosedEmbedding S ∧ ∀y:C,S (⟨0,le_rfl,short.1.le⟩,y)=q y:=by
  classical
  let Z:=↥(Ici (0:ℝ));let o:Z:=⟨0,show (0:ℝ)≤0 from le_rfl⟩
  let inc:=fun z:Z×C=>(z.1.val,z.2)
  have ic:Continuous inc:=(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have member:∀z:Z×C,inc z∈Ici (0:ℝ)×ˢ(univ:Set C):=fun z=>⟨z.1.property,trivial⟩
  let T:=fun z:Z×C=>(z.1.val,(h (inc z),z.2))
  let V:=J∘T
  have hO(y:C):ContinuousAt (h∘inc) (o,y):=(hc y).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ic.continuousAt.tendsto,Eventually.of_forall member⟩)
  have base(y:C):ContinuousAt T (o,y):=(continuous_subtype_val.comp continuous_fst).continuousAt.prodMk ((hO y).prodMk continuousAt_snd)
  have distinct:Injective (fun y:C=>V (o,y)):=by
    intro u v eq
    exact marks ((edge u).symm.trans (eq.trans (edge v)))
  have smoothRoom(y:C):∃U:Set (Z×C),U∈𝓝 (o,y) ∧ U.InjOn V ∧ (∀z∈U,z.1.val<ε→ContinuousAt V z):=by
    obtain ⟨G,gw,same⟩:=native y
    let L:=G.source∩interior {w|J w=G w}
    have lo:IsOpen L:=G.open_source.inter isOpen_interior
    have inside:T (o,y)∈L:=⟨gw,mem_interior_iff_mem_nhds.mpr same⟩
    let U:=T ⁻¹' L
    have uv:U∈𝓝 (o,y):=(base y).preimage_mem_nhds (lo.mem_nhds inside)
    have read(z:Z×C)(u:z∈U):V z=G (T z):=show T z∈{w|J w=G w} from interior_subset u.2
    refine ⟨U,uv,?_,?_⟩
    · intro z uz w uw eq
      have f:=G.injOn uz.1 uw.1 ((read z uz).symm.trans (eq.trans (read w uw)))
      exact Prod.ext (Subtype.ext (congrArg Prod.fst f)) (congrArg (fun v:ℝ×(ℝ×C)=>v.2.2) f)
    · intro z uz ne
      have cz:ContinuousAt T z:=by
        rcases lt_or_eq_of_le (show (0:ℝ)≤z.1.val from z.1.property) with positive|eq
        · have hold:ContinuousAt (h∘inc) z:=(hp (inc z) positive ne).comp ic.continuousAt
          exact (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk (hold.prodMk continuousAt_snd)
        · have oz:z=(o,z.2):=Prod.ext (Subtype.ext eq.symm) rfl
          exact oz.symm ▸ base z.2
      have co:ContinuousAt J (T z):=(G.continuousAt uz.1).congr
        (show J=ᶠ[𝓝 (T z)]G from mem_interior_iff_mem_nhds.mp uz.2).symm
      exact co.comp cz
  have Vc(y:C):ContinuousAt V (o,y):=by
    obtain ⟨U,m,_,sm⟩:=smoothRoom y
    exact sm _ (mem_of_mem_nhds m) ep
  obtain ⟨O,oo,oO,inj⟩:=compact_injectively_marked_separated_source_and_the_true_locally_embedded_original_rooms_make_the_entire_positive_time_graph_one_jointly_injective_source_collar o V distinct Vc (fun y=>by obtain ⟨U,m,f,_⟩:=smoothRoom y;exact ⟨U,m,f⟩)
  let D:=interior {z:Z×C|z.1.val<ε→ContinuousAt V z}
  have cover:({o}:Set Z)×ˢ(univ:Set C)⊆D:=by
    rintro ⟨z,y⟩ ⟨eq,_⟩;obtain rfl:z=o:=eq
    obtain ⟨U,m,_,cont⟩:=smoothRoom y
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset m (fun t ht=>cont t ht))
  obtain ⟨U,W,uo,_,u0,all,hit⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior cover
  obtain ⟨b,bp,fit⟩:=Metric.mem_nhds_iff.mp ((oo.inter uo).mem_nhds ⟨oO,u0 (mem_singleton _)⟩)
  let δ:=(min b ε)/2
  have dp:0<δ:=half_pos (lt_min bp ep)
  have db:δ<b:=(half_lt_self (lt_min bp ep)).trans_le (min_le_left _ _)
  have de:δ<ε:=(half_lt_self (lt_min bp ep)).trans_le (min_le_right _ _)
  let emb:=fun z:↥(Icc (0:ℝ) δ)×C=>((⟨z.1.val,z.1.property.1⟩:Z),z.2)
  have cv:Continuous emb:=((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have in₀(z:↥(Icc (0:ℝ) δ)×C):(emb z).1∈O∩U:=by
    apply fit
    change dist z.1.val (0:ℝ)<b
    rw [Real.dist_eq,sub_zero,abs_of_nonneg z.1.property.1]
    exact z.1.property.2.trans_lt db
  have regular:Continuous (V∘emb):=continuous_iff_continuousAt.mpr (fun z=>by
    have belongs:emb z∈D:=hit ⟨(in₀ z).2,all trivial⟩
    have hV:ContinuousAt V (emb z):=interior_subset belongs (z.1.property.2.trans_lt de)
    exact hV.comp cv.continuousAt)
  have inject:Injective (V∘emb):=by
    intro v w eq
    have z:=inj (show emb v∈O×ˢ(univ:Set C) from ⟨(in₀ v).1,trivial⟩) (show emb w∈O×ˢ(univ:Set C) from ⟨(in₀ w).1,trivial⟩) eq
    exact Prod.ext (Subtype.ext (congrArg (fun u:Z×C=>u.1.val) z)) (congrArg (fun w:Z×C=>w.2) z)
  exact ⟨δ,⟨dp,de⟩,regular.isClosedEmbedding inject,edge⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_compact_native_positive_graph_with_distinct_real_boundary_marks_and_its_own_spacetime_inverses_embeds_one_whole_closed_source_shelf
