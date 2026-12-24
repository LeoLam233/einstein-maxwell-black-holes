import TOD4_TOD5_S1_ACTUAL_THE_SAME_TRUE_CLOSED_WEAK_ROOM_RESTRICTS_TO_ANY_ACTUAL_OPEN_TRANSVERSE_SPAN_R2
import TOD4_TOD5_S1_ACTUAL_THE_ACTUAL_SHORT_BASE_AND_OLD_CLOCK_BUFFERS_GLUE_THE_TRUE_WEAK_ROOMS_INTO_ONE_COMPACT_GAMMA_R5
import TOD4_TOD5_S1_ACTUAL_THE_SPAN_OF_THE_REAL_LOCAL_SHORT_QUOTIENT_CHARTS_IS_LOCALLY_COMPACT_BEFORE_ANY_SMOOTH_TRANSITION_ESTIMATE_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 5800000 in
/-- The compact buffer and true weak section are assembled in the
open span where actual transverse charts exist. Push the buffer back
to the original short quotient, keeping every old point in its
interior, and keep the short-source graph, original label carrier and
physical inverse charts unchanged. -/
theorem actualS1_gluing_in_the_actual_open_transverse_span_retains_the_real_short_quotient_and_every_actual_weak_room_germ
    {B L X M : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace L]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace M]
    (K A₀ : Set L) (f : K→X) (FE : IsClosedEmbedding f) (AC : IsClosed A₀)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (T : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (E P F : Set X) (PF : Disjoint P F) (u : B→U) :
    let T' := actualS1ShortLocalFlowSetoid U φ r T
    let p : U→Quotient T' := Quotient.mk T'
    let D := p '' (Subtype.val ⁻¹' E)
    let q := p∘u
    let old (j : B) := τ (u j).val
    T2Space (Quotient T')→Continuous p→IsClosedEmbedding q→Continuous old→
    (∀ j,(u j).val∈closure E)→IsOpen U→
    ∀ (e : B→OpenPartialHomeomorph (Quotient T') SpaceModel)
      (G : B→ActualS1ShortClosedWeakRoom U φ r T τ id D P F E),
      (∀ j,(G j).O⊆(e j).source)→
      (∀ j,q j∈(G j).O)→(∀ j,old j∈(G j).J)→
      (∀ j k,q k∈(G j).O→ old k∈(G j).J→(G j).h (q k)=old k)→
      (∀ j y,y∈D∩(G j).O→((G j).γ y).val∈f '' (Subtype.val ⁻¹' A₀))→
      ∀ (π : X→M) (v : L→M), (∀ z : K,π (f z)=v z.val)→
      (∀ j y,y∈closure D∩(G j).O→
        ∃ d : OpenPartialHomeomorph X M,((G j).γ y).val∈d.source∧EqOn π d d.source)→
      ∃ W : Set (Quotient T'),IsCompact W∧range q⊆interior W∧
        ∃ Γ : (W∩closure D : Set (Quotient T'))→U,IsClosedEmbedding Γ∧IsCompact (range Γ)∧
          (∀ y,p (Γ y)=y.val) ∧
          (∀ y : (W∩closure D : Set (Quotient T')),∃ (k : B) (N : Set (Quotient T')),
            IsOpen N∧y.val∈N∧N⊆(G k).O∧
            ∀ z : (W∩closure D : Set (Quotient T')),z.val∈N→Γ z=(G k).γ z.val)∧
          ∃ (K' : Set L) (J : K'→K) (i : K'→U),
            K'⊆A₀∧IsCompact K'∧IsClosedEmbedding i∧range i=range Γ∧
            range u⊆range i∧(∀ z : K',(J z).val=z.val)∧(∀ z : K',(i z).val=f (J z))∧
            (∀ z : K',π (i z).val=v z.val)∧
            ∀ z : K',∃ d : OpenPartialHomeomorph X M,(i z).val∈d.source∧EqOn π d d.source := by
  classical
  intro T' p D q old T2 pC qE oldC uE Uo e G GO qO oldJ read positive π v back native
  let _ : T2Space (Quotient T') := T2
  let O : Set (Quotient T') := ⋃ j,(e j).source
  have Oo : IsOpen O := isOpen_iUnion (fun j=>(e j).open_source)
  have localC : LocallyCompactSpace O := by
    by_cases ON : O.Nonempty
    · obtain ⟨_,_,h,_⟩ :=
        actualS1_true_open_span_of_native_short_charts_is_locally_compact_without_an_independent_smooth_transition_hypothesis
          e O rfl ON
      exact h
    · constructor
      intro x
      exact (ON ⟨x.val,x.property⟩).elim
  let _ : LocallyCompactSpace O := localC
  let j : O→Quotient T' := Subtype.val
  let q' (k : B) : O := ⟨q k,mem_iUnion.mpr ⟨k,GO k (qO k)⟩⟩
  have q'E : IsClosedEmbedding q' :=
    (actualS1_compact_old_label_projection_restricts_to_the_open_true_chart_span_without_changing_its_embedding
      q qE O (fun k=>(q' k).property)).1
  let C := range q'
  let D' := j ⁻¹' D
  have CC : IsCompact C := isCompact_range q'E.continuous
  have Dread (y : O) : y∈closure D'↔y.val∈closure D :=
    (actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
      j Oo.isOpenEmbedding_subtypeVal D y).symm
  have qD (k : B) : q k∈closure D := by
    have c : u k∈closure ((Subtype.val : U→X) ⁻¹' E) :=
      (actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
        (Subtype.val : U→X) Uo.isOpenEmbedding_subtypeVal E (u k)).mp (uE k)
    apply mem_closure_iff_nhds.mpr
    intro Z ZN
    have H : p ⁻¹' Z∈𝓝 (u k) :=
      (show Tendsto p (𝓝 (u k)) (𝓝 (p (u k))) from pC.continuousAt) ZN
    obtain ⟨z,Zz,Ze⟩ := mem_closure_iff_nhds.mp c _ H
    exact ⟨p z,Zz,⟨z,Ze,rfl⟩⟩
  have CD : C⊆closure D' := by
    rintro _ ⟨k,rfl⟩
    exact (Dread (q' k)).mpr (qD k)
  let iB : C→B := fun y=>Classical.choose y.property
  have bi (y : C) : q' (iB y)=y.val := Classical.choose_spec y.property
  have iBC : Continuous iB := by
    apply q'E.isEmbedding.isInducing.continuous_iff.mpr
    have eq : q'∘iB=(Subtype.val : C→O) := funext bi
    rw [eq]
    exact continuous_subtype_val
  let G' (y : C) := (G (iB y)).restrictToOpenSpan O Oo
  have eB (y : C) : q (iB y)=y.val.val := congrArg Subtype.val (bi y)
  have yO (y : C) : y.val∈(G' y).O := by
    change y.val.val∈(G (iB y)).O
    rw [←eB y]
    exact qO (iB y)
  have read' (y z : C) (Z : z.val∈(G' y).O) (Kz : (old∘iB) z∈(G' y).J) :
      (G' y).h z.val=(old∘iB) z := by
    change z.val.val∈(G (iB y)).O at Z
    change (G (iB y)).h z.val.val=old (iB z)
    rw [←eB z]
    exact read (iB y) (iB z) ((eB z).symm ▸ Z) Kz
  have pos' (y : C) (z : O) (Z : z∈D'∩(G' y).O) :
      ((G' y).γ z).val∈f '' (Subtype.val ⁻¹' A₀) :=
    positive (iB y) z.val Z
  have native' (y : C) (z : O) (Z : z∈closure D'∩(G' y).O) :
      ∃ d : OpenPartialHomeomorph X M,((G' y).γ z).val∈d.source∧EqOn π d d.source :=
    native (iB y) z.val ⟨(Dread z).mp Z.1,Z.2⟩
  obtain ⟨W,WC,WI,CV,Γ,ΓE,ΓC,Gp,keep,germs,K',J',i,K'A,K'C,iE,iΓ,idJ,ifJ,phy,inv⟩ :=
    actualS1_true_old_clock_buffers_construct_one_compact_labelled_gamma_and_retain_its_exact_local_room_germs
      K A₀ f FE AC U φ r T τ clk j Subtype.val_injective C D' CC CD (old∘iB) (oldC.comp iBC) P F E PF
      (u∘iB) (fun y=>(eB y).symm) (fun _=>rfl) G' yO (fun y=>oldJ (iB y)) read' pos' π v back native'
  let W' := j '' W
  have W'C : IsCompact W' := WC.image continuous_subtype_val
  have qW : range q⊆interior W' := by
    rintro _ ⟨b,rfl⟩
    let z : O := q' b
    have zI : z∈interior W := WI (mem_range_self b)
    have openI : IsOpen (j '' interior W) := Oo.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (openI.mem_nhds (show q b∈j '' interior W from ⟨z,zI,rfl⟩)) (image_mono interior_subset))
  let Y := W'∩closure D
  let V := W∩closure D'
  have Y_O (y : Y) : y.val∈O := by
    obtain ⟨z,_,Z⟩ := y.property.1
    exact Z ▸ z.property
  let η (y : Y) : O := ⟨y.val,Y_O y⟩
  have ηW (y : Y) : η y∈W := by
    obtain ⟨z,Z,Eq⟩ := y.property.1
    exact (Subtype.ext Eq : z=η y) ▸ Z
  let g (y : Y) : V := ⟨η y,ηW y,(Dread (η y)).mpr y.property.2⟩
  have gC : Continuous g := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have gI : Injective g := by
    intro m n Eq
    exact Subtype.ext (congrArg (fun z : V=>z.val.val) Eq)
  have gR : Function.Surjective g := by
    intro z
    let y : Y := ⟨z.val.val,⟨z.val,z.property.1,rfl⟩,(Dread z.val).mp z.property.2⟩
    exact ⟨y,Subtype.ext (Subtype.ext rfl)⟩
  have same : range (Γ∘g)=range Γ := by
    rw [range_comp,Set.range_eq_univ.mpr gR,image_univ]
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp (W'C.inter_right isClosed_closure)
  have Γ' : IsClosedEmbedding (Γ∘g) :=
    (ΓE.continuous.comp gC).isClosedEmbedding (ΓE.isEmbedding.injective.comp gI)
  have stays : range u⊆range i := by
    rintro _ ⟨k,rfl⟩
    let c : C := ⟨q' k,mem_range_self k⟩
    have iz : iB c=k := q'E.isEmbedding.injective (bi c)
    have Z : Γ ⟨c.val,CV c.property⟩=u k := by simpa only [Function.comp_apply,iz] using keep c
    have I : u k∈range Γ := ⟨⟨c.val,CV c.property⟩,Z⟩
    rwa [iΓ]
  have localGerms (z : Y) : ∃ (k : B) (N : Set (Quotient T')),
      IsOpen N∧z.val∈N∧N⊆(G k).O∧∀ q : Y,q.val∈N→(Γ∘g) q=(G k).γ q.val := by
    obtain ⟨k,N,No,Nz,NG,REP⟩ := germs (g z)
    refine ⟨iB k,j '' N,Oo.isOpenEmbedding_subtypeVal.isOpenMap N No,⟨(g z).val,Nz,rfl⟩,?_,?_⟩
    · rintro _ ⟨y,Yy,rfl⟩
      exact NG Yy
    · intro q Q
      obtain ⟨y,Yy,eq⟩ := Q
      have id : y=(g q).val := Subtype.ext eq
      exact REP (g q) (id ▸ Yy)
  exact ⟨W',W'C,qW,Γ∘g,Γ',same.symm ▸ ΓC,fun y=>Gp (g y),localGerms,
    K',J',i,K'A,K'C,iE,iΓ.trans same.symm,stays,idJ,ifJ,phy,inv⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_gluing_in_the_actual_open_transverse_span_retains_the_real_short_quotient_and_every_actual_weak_room_germ
