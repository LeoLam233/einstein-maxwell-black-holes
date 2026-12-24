import TOD4_TOD5_S1_ACTUAL_THE_RAW_C30R_COMPACT_OLD_CUT_PAYS_EVERY_CENTERED_TRUE_WEAK_HEIGHT_IN_ONE_ACTUAL_SHORT_BASE_R3
import TOD4_TOD5_S1_ACTUAL_ONE_RAW_CENTERED_TRUE_WEAK_HEIGHT_DELIVERS_A_STRUCTURED_CANONICAL_CONTACT_ROOM_WITH_ITS_EXACT_OLD_ANCHOR_R5
import TOD4_TOD5_S1_ACTUAL_THE_REAL_OPEN_SPAN_GLUES_ALL_OLD_CHARTS_WHILE_KEEPING_THE_COMPACT_BUFFER_IN_THE_ORIGINAL_QUOTIENT_R3

namespace EMClassification
open Set Function Filter Topology Metric Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- The actual §4 compact weak graph, with its original copied
label embedding and first cone-width cap, and its own compact
buffer in the true short quotient. The second temporal clock may
use this record directly. -/
structure ActualS1RawConstructedCompactWeakGraph
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (sides : ActualS1RetainedOriginalSides H x.val) (C : Set (ActualS1OriginalLabel H)) where
  K : Set (ActualS1OriginalLabel H)
  f : K→M
  fE : IsClosedEmbedding f
  Q : Set M
  Qo : IsOpen Q
  π : M→M
  πS : ContMDiffOn STModel STModel ∞ π Q
  V : (z : M)→TVec z
  VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z
  width : ActualS1FirstThickeningPhysicalWidth H Q π V
  D₀ : Set M
  D₀_open : IsOpen D₀
  visible : D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : ActualS1OriginalLabel H | z.point∈H.outside}))
  U : Set Q
  φ : ℝ×Q→Q
  r : ℝ
  T : ActualS1ShortLocalFlowData U φ r
  quo : IsOpenQuotientMap (Quotient.mk (actualS1ShortLocalFlowSetoid U φ r T))
  baseT2 : T2Space (Quotient (actualS1ShortLocalFlowSetoid U φ r T))
  W : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r T))
  Wc : IsCompact W
  Γ : (W ∩ closure ((Quotient.mk (actualS1ShortLocalFlowSetoid U φ r T)) ''
    (Subtype.val ⁻¹' ((Subtype.val : Q→M) ⁻¹' D₀))) :
    Set (Quotient (actualS1ShortLocalFlowSetoid U φ r T)))→U
  ΓE : IsClosedEmbedding Γ
  ΓC : IsCompact (range Γ)
  Γp : ∀ q,Quotient.mk (actualS1ShortLocalFlowSetoid U φ r T) (Γ q)=q.val
  labels : Set (ActualS1OriginalLabel H)
  J : labels→K
  i : labels→U
  labelSupport : labels⊆actualS1OriginalLabelledWeakSupport H x.val sides
  labelCompact : IsCompact labels
  labelEmbedding : IsClosedEmbedding i
  labelGraph : range i=range Γ
  labelRetainsOldCut : C⊆labels
  J_is_label : ∀ z,(J z).val=z.val
  copied : ∀ z,(i z).val.val=f (J z)
  oldNotRim : ∀ z : labels,z.val∈C→Quotient.mk (actualS1ShortLocalFlowSetoid U φ r T) (i z)∈interior W
  trueProjection : ∀ z,π (i z).val.val=z.val.point
  trueInverse : ∀ z,∃ d : OpenPartialHomeomorph Q M,(i z).val∈d.source∧EqOn (π∘Subtype.val) d d.source

set_option maxHeartbeats 9500000 in
/-- Starting with the original C30R compact marked cofinal core,
construct one compact weak graph from all of its own local weak
heights. The common anchors are actual separated old labels, its
closed contacts and local inverses remain in the original physical
copy, and every retained original old label lies over the interior
of the same compact graph buffer. -/
theorem ClassificationInput.actualS1_raw_c30r_marked_compact_truncation_constructs_its_true_compact_weak_graph_and_retains_every_old_label_on_its_interior_base
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (sides : ActualS1RetainedOriginalSides H x.val)
    (original : ∃ (c : Fin H.endCount→ℝ) (K : Set M),IsCompact K∧
      (∀ i,(H.finiteEnds i).R₀<c i)∧
      closure (range H.cut.inclusion)=K∪⋃ i,endTail (H.finiteEnds i).ι (c i)∧
      Disjoint K (⋃ i,endTail (H.finiteEnds i).ι (c i))) :
    ∃ R₀>H.R,∀ R≥R₀,Nonempty (ActualS1RawConstructedCompactWeakGraph H x sides
      (H.actualS1SelectedTruncatedOldClosure x R)) := by
  classical
  obtain ⟨R₀,R₀H,build⟩ :=
    H.actualS1_raw_c30r_retained_compact_labels_pay_every_centered_true_weak_height_on_their_one_native_short_base_with_the_same_smooth_width_observer
      x sides original
  refine ⟨R₀,R₀H,?_⟩
  intro R RR
  let L := ActualS1OriginalLabel H
  let C := H.actualS1SelectedTruncatedOldClosure x R
  obtain ⟨CC,CS,_,K,f,Q,D₀,π,V,fE,CK,_,Qo,CQ,πS,Do,DE,DP,back,VS,⟨width⟩,
    τ,B,b,Φ,_,_,_,_,_,_,_,_,U,r,DU,A,Uo,op,T2,oldE,_,_,clk,oneRoom⟩ := build R RR
  let P := π∘(Subtype.val : Q→M)
  let D : Set Q := Subtype.val ⁻¹' (f '' (Subtype.val ⁻¹' C))
  let E : Set Q := Subtype.val ⁻¹' D₀
  let φ : ℝ×Q→Q := fun p=>Φ (p.2,p.1)
  let T := actualS1ShortLocalFlowSetoid U φ r A
  let p : U→Quotient T := Quotient.mk T
  let u (z : D) : U := ⟨z.val,DU z.property⟩
  let vis := p '' (Subtype.val ⁻¹' E)
  let Past := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
  let Fut := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
  have PF : Disjoint Past Fut := by
    apply Set.disjoint_left.mpr
    intro z a b
    obtain ⟨v,Vv,Ve⟩ := a
    obtain ⟨w,Ww,We⟩ := b
    have eq : v=w := Subtype.ext (Ve.trans We.symm)
    exact Set.disjoint_left.mp sides.disjoint Vv (eq.symm ▸ Ww)
  let label (z : C) : K := ⟨z.val,interior_subset (CK z.property)⟩
  let cp (z : C) : Q := ⟨f (label z),CQ ⟨label z,z.property,rfl⟩⟩
  have cpC : Continuous cp :=
    (fE.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have Dc : IsCompact D := by
    have dRange : D=range cp := by
      ext z
      constructor
      · rintro ⟨k,kC,kEq⟩
        exact ⟨⟨k.val,kC⟩,Subtype.ext kEq⟩
      · rintro ⟨k,rfl⟩
        exact ⟨label k,k.property,rfl⟩
    let _ : CompactSpace C := isCompact_iff_compactSpace.mp CC
    rw [dRange]
    exact isCompact_range cpC
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp Dc
  obtain ⟨K',j',f',_,j'id,f'read,f'E,supp⟩ :=
    actualS1_original_closed_label_embedding_restricts_to_the_genuine_short_source_with_the_same_original_support K f fE Q
  let S₀ := actualS1OriginalLabelledWeakSupport H x.val sides
  have oldPacked (z : D) : ∃ k : K,k.val∈C∧
      (u z).val∈closure E∧P (u z).val=k.val.point := by
    obtain ⟨k,kC,kEq⟩ : ∃ k : K,k.val∈C∧f k=z.val.val := z.property
    have kQ : f k∈Q := kEq.symm ▸ z.val.property
    have clos := H.actualS1_every_original_retained_copy_label_is_in_the_closure_of_its_own_open_copied_exterior
      K f fE.continuous Q Qo k (CK kC) kQ
    rw [←DE,kEq] at clos
    refine ⟨k,kC,?_,?_⟩
    · exact (actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
        Subtype.val Qo.isOpenEmbedding_subtypeVal D₀ z.val).mp clos
    · change π z.val.val=k.val.point
      rw [←kEq]
      exact back k kQ
  have rooms (z : D) : ∃ (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
      (W : ActualS1ShortClosedWeakRoom U φ r A τ id vis Past Fut E),
      W.O⊆e.source∧p (u z)∈W.O∧τ z.val∈W.J∧
      MapsTo (Subtype.val∘W.γ) (vis∩W.O) (f' '' (Subtype.val ⁻¹' S₀))∧
      (∀ q∈closure vis∩W.O,∃ d : OpenPartialHomeomorph Q M,(W.γ q).val∈d.source∧EqOn P d d.source)∧
      (∀ k : D,p (u k)∈W.O→τ k.val∈W.J→ W.h (p (u k))=τ k.val)∧ContinuousAt τ z.val := by
    obtain ⟨k,kC,kEq,G,N,F,y,yV,atZ,_,buf,loS,hiS,simple,reads,
      W₁,W,_,Wo,mid,WW,WV,e,bse,Nr,eT,_,rep,exactO,move,comp,v,h,vy,h0,hc,hh⟩ := oneRoom z
    let a := τ z.val
    have kQ : f k∈Q := kEq.symm ▸ z.val.property
    have zEq : (⟨f k,kQ⟩ : Q)=z.val := Subtype.ext kEq
    have kU : (⟨f k,kQ⟩ : Q)∈U := zEq.symm ▸ DU z.property
    have tmid : a∈Ioo (a-Nr.ρ) (a+Nr.ρ) :=
      ⟨by linarith only [Nr.ρ_pos],by linarith only [Nr.ρ_pos]⟩
    have src : (a,y)∈G.F.source := (Nr.buffer
      (show (y,a)∈ball y Nr.r×ˢIoo (a-Nr.ρ) (a+Nr.ρ) from ⟨mem_ball_self Nr.r_pos,tmid⟩)).1
    let Hf := G.F
    have target : z.val∈Hf.target := atZ ▸ G.F.map_source src
    have τloc : τ =ᶠ[𝓝 z.val] (fun z=>(Hf.symm z).1) := by
      filter_upwards [Hf.open_target.eventually_mem target] with w Ww
      have eq := G.clk (Hf.symm w) (Hf.map_target Ww)
      rwa [Hf.right_inv Ww] at eq
    have τat : ContinuousAt τ z.val :=
      (continuous_fst.continuousAt.comp
        (Hf.continuousOn_symm.continuousAt (Hf.open_target.mem_nhds target))).congr τloc.symm
    obtain ⟨G',GO,Gz,Gt,Gp,Gi,Gr⟩ :=
      H.actualS1_one_raw_centered_weak_height_gives_one_structured_canonical_contact_room_over_the_very_same_short_quotient
        x sides K C K' CK f fE Q Qo CQ π back f' (supp S₀) D₀ DE V τ U Uo φ r A clk k kC kQ kU G N F y yV a
        (atZ.trans zEq.symm) buf loS hiS simple reads W₁ W Wo mid WW WV e bse Nr eT rep exactO move comp v h vy h0 hc hh op
    have eqU : (⟨⟨f k,kQ⟩,kU⟩ : U)=u z := Subtype.ext zEq
    refine ⟨e,G',GO,eqU ▸ Gz,Gt,Gp,Gi,?_,τat⟩
    intro w Ww Tw
    obtain ⟨l,lC,wl,pl⟩ := oldPacked w
    exact Gr (u w) l.val wl pl (CS lC) Ww Tw
  choose e G GO oldO oldJ pos inv anchor τat using rooms
  have τC : Continuous (fun j : D=>τ (u j).val) :=
    continuous_iff_continuousAt.mpr fun z=>(τat z).comp continuous_subtype_val.continuousAt
  have Bk (z : K') : P (f' z)=z.val.point := by
    change π (f' z).val=z.val.point
    have q' : f (j' z)∈Q := (f'read z) ▸ (f' z).property
    rw [f'read,back (j' z) q',j'id]
  obtain ⟨W,WC,oldW,Γ,ΓE,ΓC,Γp,G₀,J,i,Gs,Gc,iE,iΓ,keep,Jid,Gi,phy,native⟩ :=
    actualS1_gluing_in_the_actual_open_transverse_span_keeps_the_original_short_quotient_and_its_own_compact_buffer
      K' S₀ f' f'E (actualS1_original_labelled_weak_support_is_closed H x.val sides)
      U φ r A τ clk E Past Fut PF u T2 op.continuous oldE τC
      (fun z=>(oldPacked z).choose_spec.2.1) Uo e G GO oldO oldJ anchor pos P (fun z=>z.point) Bk inv
  have sameLabel (z : G₀) : (j' (J z)).val=z.val := (j'id (J z)).trans (Jid z)
  have sameCopy (z : G₀) : (i z).val.val=f (j' (J z)) :=
    (congrArg Subtype.val (Gi z)).trans (f'read (J z))
  have oldG : C⊆G₀ := by
    intro l lC
    let k : K := ⟨l,interior_subset (CK lC)⟩
    let z : D := ⟨⟨f k,CQ ⟨k,lC,rfl⟩⟩,⟨k,lC,rfl⟩⟩
    obtain ⟨w,Ww⟩ := keep (mem_range_self z)
    have originalCopy : f (j' (J w))=f k :=
      (sameCopy w).symm.trans (congrArg (fun y : U=>y.val.val) Ww)
    have lx : w.val=l := (sameLabel w).symm.trans (congrArg Subtype.val (fE.isEmbedding.injective originalCopy))
    exact lx ▸ w.property
  have oldInt (z : G₀) (Z : z.val∈C) : p (i z)∈interior W := by
    have JC : (j' (J z)).val∈C := (sameLabel z).symm ▸ Z
    let z' : D := ⟨(i z).val,⟨j' (J z),JC,(sameCopy z).symm⟩⟩
    exact oldW ⟨z',rfl⟩
  exact ⟨⟨K,f,fE,Q,Qo,π,πS,V,VS,width,D₀,Do,DE,U,φ,r,A,op,T2,W,WC,Γ,ΓE,ΓC,Γp,
    G₀,j'∘J,i,Gs,Gc,iE,iΓ,oldG,sameLabel,sameCopy,oldInt,phy,native⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_raw_c30r_marked_compact_truncation_constructs_its_true_compact_weak_graph_and_retains_every_old_label_on_its_interior_base
