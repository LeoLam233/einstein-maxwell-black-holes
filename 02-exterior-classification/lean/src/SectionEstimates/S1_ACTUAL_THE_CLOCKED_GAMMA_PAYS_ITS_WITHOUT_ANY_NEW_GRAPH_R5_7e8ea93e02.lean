import TOD4_TOD5_S1_ACTUAL_THE_REAL_GAMMA_FRONTIER_IS_EITHER_THE_FIXED_ORIGINAL_ANNULUS_OR_ONE_OF_ITS_TWO_TRUE_SIGNED_RIMS_R4

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 35000000 in
/-- For the actual retained weak graph, use its own trimmed second-clock
certificate on the larger collar. Its two strict signed artificial rims
are compact even though the artificial frontier need not be smooth:
on the real compact rim the same continuous clock never vanishes.
Away from the compact nonsmooth carrier the old graph is its actual
smooth spacelike DOC cut. The fixed far part lies in this open old
room. All sets are based on the very same copied graph and original
separated labels, not defined by changing the cut at its boundary. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_its_own_clocked_compact_gamma_pays_both_rim_signs_and_the_true_open_annular_transition
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val}
    (core : H.OriginalMarkedCofinalCore) :
    ∃ R₀>H.R,∀ (R : ℝ),R₀≤R→∀ s>H.R,s<R→
      ∀ B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides (H.actualS1SelectedTruncatedOldClosure x R),
      let G := B.catalogue.data.core
      let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
      let p : G.U→Quotient T := Quotient.mk T
      let P := G.π∘(Subtype.val : G.Q→M)
      let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
      let D := p '' (Subtype.val ⁻¹' E)
      let Y : Set (Quotient T) := G.W∩closure D
      let j : Y→G.Q := Subtype.val∘G.Γ
      let pphys := P∘j
      let Far : Set M := H.selectedEnd.ι '' {u : SpaceModel|R≤‖u‖}
      ∀ (L L' : Set (Quotient T)) (LC : IsCompact L) (_LC' : IsCompact L')
        (LW : L⊆G.W) (_collar : L⊆interior L') (_stay : L'⊆interior G.W)
        (_buffer : ∀ q : Y,q.val∈L'→j q∈B.buffer)
        (old : ∀ l : G.labels,l.val∈H.actualS1SelectedTruncatedOldClosure x R→p (G.i l)∈interior L),
        let G' := (B.trimNativeCatalogue L LC LW old).catalogue.data.core
        ActualS1SameRawSecondClockWithNativeSources H x sides R s G' →
        let Z := range (fun z : G'.labels=>(G'.i z).val)
        ∃ (K V : Set (Quotient T)) (τ₂ : G.Q→ℝ) (J : Finset Z)
          (A : Z→OpenPartialHomeomorph G.Q M) (m : Z→M) (U : Z→Set G.Q)
          (Rp Rf : Set Y),
          let K₀ := (Subtype.val : Y→Quotient T) ⁻¹' K
          let Fixed := K₀∩pphys ⁻¹' Far
          let Bad := K₀∩pphys ⁻¹' H.outsideᶜ
          let clock := τ₂∘j
          IsCompact K∧L⊆interior K∧K⊆interior L'∧
          IsCompact K₀∧IsCompact Fixed∧IsCompact Bad∧Disjoint Fixed Bad∧
          IsOpen V∧(∀ y : Y,y.val∈V↔j y∈B.buffer∧y.val∈interior G.W∧pphys y∈H.outside)∧
          Fixed⊆(Subtype.val : Y→Quotient T) ⁻¹' V∧
          K₀\Bad⊆(Subtype.val : Y→Quotient T) ⁻¹' V∧
          ContinuousOn clock K₀∧
          IsCompact Rp∧IsCompact Rf∧Disjoint Rp Rf∧Rp∪Rf⊆Bad∧
          Rp∪Rf⊆(Subtype.val : Y→Quotient T) ⁻¹' L∧
          (∀ y∈Rp,clock y<0∧∃ l : G.labels,G.i l=G.Γ y∧
            l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.past)∧
          (∀ y∈Rf,0<clock y∧∃ l : G.labels,G.i l=G.Γ y∧
            l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.future)∧
          (∀ y : Y,y.val∈frontier (interior L)→y∈Fixed∨y∈Rp∨y∈Rf)∧
          (∀ y∈K₀,j y∈⋃ r∈J,U r)∧
          (∀ r∈J,IsOpen (U r)∧U r⊆(A r).source∧
            MapsTo P (closure (U r)) (extChartAt STModel (m r)).source∧EqOn P (A r) (A r).source)∧
          (∀ r∈J,ContMDiffOn STModel RModel ∞ (τ₂∘(A r).symm) ((A r) '' U r))∧
          (∀ r∈J,∀ y∈U r,∀ v : SpaceTimeModel,
            let a := extChartAt STModel (m r)
            let z := a (G.π y.val)
            let g := H.actualS1AuxiliaryWrittenMetric G.V (m r)
            let g₁ := coordTensor H.g (m r)
            chartB g z v v=1→chartB g₁ z v v≤0→
              chartB g₁ z v (writtenTime G.V (m r) z)≤0→
              (1/2:ℝ)≤fderiv ℝ (τ₂∘(A r).symm∘a.symm) z v) := by
  classical
  obtain ⟨R₀,R₀H,frontierCover⟩ :=
    ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_unchanged_old_annulus_and_two_genuine_labels_cover_the_transverse_rim_of_its_own_Gamma
      (H:=H) (x:=x) (sides:=sides) core
  refine ⟨R₀,R₀H,?_⟩
  intro R RR s sH sR B G T p P E D Y j pphys Far L L' LC LC' LW collar stay buffer old G' Clock Z
  let _ : T2Space (Quotient T) := G.baseT2
  obtain ⟨K,UP,UF,τ₂,J,A,m,U,KC,LK,KL',_,_,_,partP,partF,reach,charts,smooth,price,pos,neg⟩ :=
    B.actual_same_trimmed_original_section_has_its_own_clock_on_a_true_compact_collared_smoothing_domain
      L L' LC LC' LW collar (stay.trans interior_subset) old Clock
  let K₀ := (Subtype.val : Y→Quotient T) ⁻¹' K
  let Fixed := K₀∩pphys ⁻¹' Far
  let Bad := K₀∩pphys ⁻¹' H.outsideᶜ
  let clock := τ₂∘j
  have KL : L⊆K := LK.trans interior_subset
  obtain ⟨FC,BC,FB,fr⟩ := frontierCover R RR B K L KC LC KL old s sH sR
  have jC : Continuous j := continuous_subtype_val.comp G.ΓE.continuous
  have pC : Continuous pphys := B.physical.comp jC
  have YC : IsClosed Y := G.Wc.isClosed.inter isClosed_closure
  have Kc : IsCompact K₀ := by
    apply Subtype.isCompact_iff.mpr
    have E' : (Subtype.val : Y→Quotient T) '' K₀=K∩Y := by
      ext y
      constructor
      · rintro ⟨v,V,rfl⟩
        exact ⟨V,v.property⟩
      · intro V
        exact ⟨⟨y,V.2⟩,V.1,rfl⟩
    rw [E']
    exact KC.inter_right YC
  have bufferK (y : Y) (Yk : y∈K₀) : j y∈B.buffer := buffer y (interior_subset (KL' Yk))
  have inCore (y : Y) (Yk : y∈K₀) : y.val∈interior G.W := stay (interior_subset (KL' Yk))
  let O : Set Y := j ⁻¹' B.buffer∩(Subtype.val : Y→Quotient T) ⁻¹' interior G.W∩pphys ⁻¹' H.outside
  have Oo : IsOpen O :=
    ((B.buffer_open.preimage jC).inter (isOpen_interior.preimage continuous_subtype_val)).inter
      (H.actualOutside_isOpen.preimage pC)
  obtain ⟨V,Vo,VR⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp Oo
  have reads (y : Y) : y.val∈V↔j y∈B.buffer∧y.val∈interior G.W∧pphys y∈H.outside := by
    change y∈(Subtype.val : Y→Quotient T) ⁻¹' V↔_
    rw [VR]
    exact ⟨fun v=>⟨v.1.1,v.1.2,v.2⟩,fun v=>⟨⟨v.1,v.2.1⟩,v.2.2⟩⟩
  have nativeOld : K₀\Bad⊆(Subtype.val : Y→Quotient T) ⁻¹' V := by
    rintro y ⟨YK,NY⟩
    exact (reads y).mpr ⟨bufferK y YK,inCore y YK,by
      by_contra N
      exact NY ⟨YK,N⟩⟩
  have fixedOld : Fixed⊆(Subtype.val : Y→Quotient T) ⁻¹' V :=
    fun y Yf=>nativeOld ⟨Yf.1,fun B=>Set.disjoint_left.mp FB Yf B⟩
  have clockC : ContinuousOn clock K₀ := by
    intro y Yk
    obtain ⟨z,ZS⟩ := mem_iUnion.mp (reach y Yk)
    obtain ⟨Jz,Yz⟩ := mem_iUnion.mp ZS
    obtain ⟨Uo,US,_,_⟩ := charts z Jz
    have C : ContinuousOn ((τ₂∘(A z).symm)∘(A z)) (U z) :=
      (smooth z Jz).continuousOn.comp ((A z).continuousOn.mono US) (fun a A'=>⟨a,A',rfl⟩)
    have τC : ContinuousOn τ₂ (U z) :=
      C.congr (fun a A'=>congrArg τ₂ ((A z).left_inv (US A')).symm)
    have yj : ContinuousAt j y := jC.continuousAt
    have tC : ContinuousAt τ₂ (j y) := τC.continuousAt (Uo.mem_nhds Yz)
    exact (ContinuousAt.comp (f:=j) tC yj).continuousWithinAt
  let Tail := saturation H.flow (endTail H.selectedEnd.ι s)
  let Rim : Set Y := (Subtype.val : Y→Quotient T) ⁻¹' frontier L∩pphys ⁻¹' Tailᶜ
  have LClo : IsClosed L := LC.isClosed
  have inL (y : Y) (ZY : y∈Rim) : y.val∈L := by
    have ZL : y.val∈closure L := ZY.1.1
    rwa [LClo.closure_eq] at ZL
  have RimK : Rim⊆K₀ := fun y ZY=>KL (inL y ZY)
  have TailO : IsOpen Tail := H.actualS1_same_selected_end_has_its_genuine_open_stationary_collar_at_every_farther_radius s sH
  have RimC : IsCompact Rim := by
    have Zc : IsClosed Rim := (isClosed_frontier.preimage continuous_subtype_val).inter
      (TailO.isClosed_compl.preimage pC)
    exact Kc.of_isClosed_subset Zc RimK
  let Rm := (Subtype.val : G'.labels→ActualS1OriginalLabel H) ''
    {l : G'.labels|p (G'.i l)∈frontier L∧l.val.point∉Tail}
  let Past := actualS1OriginalLabelledOldSideBand H x.val sides.past
  let Fut := actualS1OriginalLabelledOldSideBand H x.val sides.future
  have miss : Rm⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ :=
    Clock.2.1
  obtain ⟨_,both⟩ := H.actualS1_true_old_sign_bands_partition_the_complement_of_the_same_labelled_old_cut x.val sides
  have split (y : Y) (Yr : y∈Rim) :
      y∈Bad∧
      ((clock y<0∧∃ l : G.labels,G.i l=G.Γ y∧l.val∈Past)∨
        (0<clock y∧∃ l : G.labels,G.i l=G.Γ y∧l.val∈Fut)) := by
    let y' : (L∩closure D : Set (Quotient T)) := ⟨y.val,inL y Yr,y.property.2⟩
    have EΓ : G'.Γ y'=G.Γ y := rfl
    obtain ⟨l,Ei⟩ : G'.Γ y'∈range G'.i := G'.labelGraph.symm ▸ mem_range_self y'
    have E : G'.i l=G.Γ y := Ei.trans EΓ
    have Et : p (G'.i l)=y.val := (congrArg p E).trans (G.Γp y)
    have Epoint : pphys y=l.val.point := by
      change P (G.Γ y).val=l.val.point
      rw [←E]
      exact G'.trueProjection l
    have Lr : l.val∈Rm := ⟨l,⟨Et.symm ▸ Yr.1,by
      intro Lt
      exact Yr.2 (Epoint.symm ▸ Lt)⟩,rfl⟩
    have NoOld := miss Lr
    have out : pphys y∉H.outside := by
      intro Yout
      have PointOut : l.val.point∈H.outside := Epoint ▸ Yout
      have Cut := H.actualS1_labelled_weak_support_reads_the_old_cut_in_the_actual_exterior
        x.val x.property sides l.val (G'.labelSupport l.property) PointOut
      exact NoOld (subset_closure ⟨⟨l.val.point,PointOut⟩,Cut,rfl⟩)
    have gmem := l.property
    change l.val∈(Subtype.val : G.labels→ActualS1OriginalLabel H) '' ((p∘G.i) ⁻¹' L) at gmem
    obtain ⟨k,_,ek⟩ := gmem
    have kval : l.val∈G.labels := ek ▸ k.property
    let k' : G.labels := ⟨l.val,kval⟩
    have kk : k=k' := Subtype.ext ek
    have keq : G.i k=G'.i l := by
      rw [kk]
      rfl
    have Ec : τ₂ (G'.i l).val=clock y := congrArg (τ₂∘Subtype.val) E
    have pf : l.val∈Past∪Fut := both.symm ▸ NoOld
    refine ⟨⟨RimK Yr,out⟩,?_⟩
    rcases pf with lp|lf
    · exact Or.inl ⟨Ec ▸ (neg l (partP ⟨Lr,lp⟩)),k,keq.trans E,ek.symm ▸ lp⟩
    · exact Or.inr ⟨Ec ▸ (pos l (partF ⟨Lr,lf⟩)),k,keq.trans E,ek.symm ▸ lf⟩
  let _ : CompactSpace Rim := isCompact_iff_compactSpace.mp RimC
  let Rclock : Rim→ℝ := clock∘Subtype.val
  have Rc : Continuous Rclock := clockC.comp_continuous continuous_subtype_val (fun y=>RimK y.property)
  let Rp : Set Y := (Subtype.val : Rim→Y) '' (Rclock ⁻¹' Iic (0:ℝ))
  let Rf : Set Y := (Subtype.val : Rim→Y) '' (Rclock ⁻¹' Ici (0:ℝ))
  have RpC : IsCompact Rp := (isClosed_Iic.preimage Rc).isCompact.image continuous_subtype_val
  have RfC : IsCompact Rf := (isClosed_Ici.preimage Rc).isCompact.image continuous_subtype_val
  have spp (y : Y) (M : y∈Rp) :
      clock y<0∧∃ l : G.labels,G.i l=G.Γ y∧l.val∈Past := by
    rcases M with ⟨q,Q,rfl⟩
    exact ((split q.val q.property).2).resolve_right (fun S=>not_lt_of_ge Q S.1)
  have spf (y : Y) (M : y∈Rf) :
      0<clock y∧∃ l : G.labels,G.i l=G.Γ y∧l.val∈Fut := by
    rcases M with ⟨q,Q,rfl⟩
    exact ((split q.val q.property).2).resolve_left (fun S=>not_lt_of_ge Q S.1)
  have pfd : Disjoint Rp Rf :=
    Set.disjoint_left.mpr (fun y A B=>not_lt_of_ge (spf y B).1.le (spp y A).1)
  have inRim : Rp∪Rf⊆Rim := by
    rintro y (⟨q,_,rfl⟩|⟨q,_,rfl⟩)
    · exact q.property
    · exact q.property
  have frontier (y : Y) (Yf : y.val∈frontier (interior L)) : y∈Fixed∨y∈Rp∨y∈Rf := by
    rcases fr y Yf with A|⟨l,Eq,off,_⟩
    · exact Or.inl A
    have pE : pphys y=l.val.point := by
      change P (G.Γ y).val=l.val.point
      rw [←Eq]
      exact G.trueProjection l
    have Yr : y∈Rim := ⟨⟨closure_mono interior_subset Yf.1,by simpa only [interior_interior] using Yf.2⟩,
      fun Tm=>off (pE ▸ Tm)⟩
    let w : Rim := ⟨y,Yr⟩
    rcases le_total (clock y) 0 with le|le
    · exact Or.inr (Or.inl ⟨w,le,rfl⟩)
    · exact Or.inr (Or.inr ⟨w,le,rfl⟩)
  exact ⟨K,V,τ₂,J,A,m,U,Rp,Rf,KC,LK,KL',Kc,FC,BC,FB,Vo,reads,fixedOld,nativeOld,
    clockC,RpC,RfC,pfd,inRim.trans (fun y Y=> (split y Y).1),
    inRim.trans (fun y Y=>inL y Y),spp,spf,frontier,reach,charts,smooth,price⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_its_own_clocked_compact_gamma_pays_both_rim_signs_and_the_true_open_annular_transition
