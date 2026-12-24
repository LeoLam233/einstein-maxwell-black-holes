import TOD4_TOD5_S1_ACTUAL_THE_DISTINGUISHED_NATIVE_SMOOTHED_SECTION_HAS_ITS_OWN_ENTIRE_FINITE_SEPARATED_EDGE_WITH_NO_REPLACEMENT_OF_THE_CUT_R5
import TOD4_TOD5_S1_ACTUAL_THE_UNMODIFIED_OLD_CUT_OUTSIDE_ITS_TRUE_WORKING_BAND_CANNOT_CREATE_ANOTHER_FINITE_LABEL_R3
import C30RNativeFiniteEdgeSingleMarkedRecutR2

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

private theorem other_end_native_mixed_mark_equal_point_keeps_the_actual_fitted_rho
    (H : ClassificationInput (M:=M) (S:=S)) {p p' : M} {t : ℝ} {y : SpaceModel}
    (A : ActualS1NativeTerminalFinitePhysicalFace H p t y) (e : p=p') :
    ((e ▸ A : ActualS1NativeTerminalFinitePhysicalFace H p' t y).rho)=A.rho := by
  cases e
  rfl

/-- One honest registered compact edge for the same original cut: not a family
of inferred ambient boundaries. The label and the tagged physical defining
function stay fixed when the future or past reader is used. -/
def ActualS1CompleteMarkedMixedFiniteEdge
    (H:ClassificationInput (M:=M) (S:=S)) (core:Set H.outside) : Prop :=
  let Ed:=closure (actualS1OriginalInteriorLabels H core)∩{l|l.point∉H.outside}
  IsCompact Ed ∧ ∃k:Ed→Bool×(M×SpaceTimeModel),H.IntrinsicMixedFiniteSectionMark Ed k ∧
    ∀l:Ed,∃ (t:ℝ)(y:SpaceModel)(A:ActualS1NativeTerminalFinitePhysicalFace H l.val.point t y) (V U:Set M),
      IsOpen V ∧ V⊆H.outside ∧ l.val.germ=𝓝[V] l.val.point ∧ IsOpen U ∧ l.val.point∈U ∧
      (let Win:=OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V
       IsOpen Win ∧ l.val∈Win ∧ IsPreconnected (Win∩Ed)) ∧
      (∀ u:H.outside,u.val∈U∩V→(u∈core↔A.rho u.val=0)) ∧
        let p:=l.val.point
        let K:Set M:={w|∃v:SpaceModel,(A.height v,v)∈A.F.source ∧ A.F (A.height v,v)=(extChartAt STModel A.m) w}
        (p∉H.HplusClosed∩H.HminusClosed→∀s∈H.originalCenteredAffineDomain (k l).2,0<s→
          (H.originalCenteredAffinePhase (k l).2 s).1∉closure (Subtype.val '' core)) ∧
        (p∈H.HplusClosed∩H.HminusClosed→∃R:H.ActualDoubleAxisMark l.val,(k l).2=R.phase true ∧
          (∀ᶠ w in 𝓝 p,w∈R.side→(w∈(Subtype.val:H.outside→M) '' core ↔ w∈K)) ∧
          let E:=K∩closure R.side∩(H.HplusClosed∪H.HminusClosed)
          let Z:=OriginalCornerTransversePlane R.room.axis
          ∃(G:R.room.ActualPhysicalFootChart true R.side)(P:R.room.ActualPhysicalFootChart false R.side)
            (B:Set Z)(N:Set E),IsOpen B ∧ (0:Z)∈B ∧ IsOpen N ∧ (∃w:N,w.val.val=p) ∧
            ∃i:B≃ₜN,(∀v:B,(i v).val.val∈H.HplusClosed→(G.read (i v).val.val).1=v.val) ∧
              (∀v:B,(i v).val.val∈H.HminusClosed→(P.read (i v).val.val).1=v.val) ∧
              (∀w:N,w.val.val∈H.HplusClosed→(i.symm w).val=(G.read w.val.val).1) ∧
              (∀w:N,w.val.val∈H.HminusClosed→(i.symm w).val=(P.read w.val.val).1))

theorem ClassificationInput.actual_all_complete_native_finite_face_germs_of_one_actual_acausal_cut_give_its_intrinsic_mixed_edge
    (H:ClassificationInput (M:=M) (S:=S)) (core:Set H.outside)
    (ac:∀a b:H.outside,a∈core→b∈core→CausalIn H.g H.timeDirection H.outside a b→a=b) :
    let Ed:=closure (actualS1OriginalInteriorLabels H core)∩{l|l.point∉H.outside}
    IsCompact Ed →
    (∀l∈Ed,∃(t:ℝ)(y:SpaceModel)(A:ActualS1NativeTerminalFinitePhysicalFace H l.point t y)
      (V U:Set M),IsOpen V∧V⊆H.outside∧l.germ=𝓝[V] l.point∧IsOpen U∧l.point∈U∧
      (let Win:=OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V
       IsOpen Win ∧ l∈Win ∧ IsPreconnected (Win∩Ed)) ∧
      ∀u:H.outside,u.val∈U∩V→(u∈core↔A.rho u.val=0)) →
    ActualS1CompleteMarkedMixedFiniteEdge H core := by
  intro Ed compact fit
  obtain ⟨k,marks,use⟩:=H.the_whole_actual_finite_edge_owns_a_single_intrinsic_signed_mark_and_reads_ordinary_nonreturn_and_both_double_feet_from_the_true_terminal_selected_side_at_each_given_label core ac
  refine ⟨compact,k,marks,?_⟩
  intro l
  obtain ⟨t,y,A,V,U,Vo,Vi,vg,Uo,Up,Win,read⟩:=fit l.val l.property
  exact ⟨t,y,A,V,U,Vo,Vi,vg,Uo,Up,Win,read,use l t y A V U vg Uo Up read⟩

set_option maxHeartbeats 24000000 in
/-- Stronger finite-label reading of the r21/r5 native fitted terminal; the
initial label catalogue is the actual sufficiently far radial truncation.
The two old-band and new-side conclusions are used on the SAME section and
the SAME old pocket.  No global side label, global injectivity, nor second
choice of terminal S₁ is supplied. -/
theorem ClassificationInput.actual_the_fitted_new_native_terminal_of_the_genuine_original_radial_cut_owns_the_complete_compact_mixed_edge_and_both_original_corner_axes_through_its_own_rho
    (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior)
    (sides:ActualS1RetainedOriginalSides H x.val) :
    ∃ R₀>H.R,∀ Rcut≥R₀,let C:=H.actualS1SelectedTruncatedOldClosure x Rcut
    ∀ B:ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C,
    let G := B.catalogue.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let τ := B.catalogue.data.τ
    let Y : Set (Quotient T) := G.W∩closure D
    let old := fun y : Y=>τ (G.Γ y).val
    ∀ (_q₀ : Quotient T) (L V₀ V₁ : Set (Quotient T)),IsCompact L→L⊆G.W→IsOpen V₀→IsOpen V₁→
      closure V₀⊆V₁→V₁⊆L→(∀ q : Y,q.val∈L→(G.Γ q).val∈B.buffer)→
      (∀ l : G.labels,l.val∈C→p (G.i l)∈V₀) →
      ∃ ρ>0,∃ (R : Set H.outside) (base : R→Y) (time : R→ℝ) (lift : R→G.U),
        IsOpen R∧Continuous base∧Continuous time∧
        (∀ v : R,p (lift v)=(base v).val∧(base v).val∈V₁∧(lift v).val∈E∧
          time v=τ (lift v).val ∧ P (lift v).val=v.val.val) ∧
        let W : Set H.outside := {v|∃ Z : v∈R,(base ⟨v,Z⟩).val∈V₀ ∧ |time ⟨v,Z⟩-old (base ⟨v,Z⟩)|<ρ}
        closure W⊆R ∧
        (∀ y : Y,y.val∈V₀→∀ E' : (G.Γ y).val∈E,
          (⟨P (G.Γ y).val,B.outside E'⟩ : H.outside)∈W)∧
        ∃ Lcap : Set M,IsCompact Lcap∧(∀ z∈W,z.val∈Lcap)∧
        ∀ (Tail : Set H.outside) (t₀ : H.outside),t₀∈Tail→IsPreconnected Tail→
          Tail⊆H.cutComponent x.val→Disjoint Tail W→
          ∀ (K : Set M),IsCompact K→(∀ z∈H.cutComponent x.val\Tail,z.val∈K)→
          ∀ (new : Y→ℝ),Continuous new→
          (∀ y : Y,y.val∈closure V₀→|new y-old y|≤ρ/3)→
          (∀ y : Y,y.val∈L→y.val∈frontier V₀→
            (∃ l : G.labels,G.i l=G.Γ y∧l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.past∧old y<new y) ∨
            (∃ l : G.labels,G.i l=G.Γ y∧l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.future∧new y<old y) ∨
            (new=ᶠ[𝓝 y]old)∧P (G.Γ y).val∈H.outside)→
          (∀ y : Y,y.val∈closure V₀→
            let Past := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
            let Fut := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
            ∃ (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
              (B₁ : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T τ id D Past Fut E)
              (A : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T τ E Past Fut D e B₁)
              (O : Set (Quotient T)) (h : SpaceModel→ℝ),
              let κ := (new y,e y.val)
              let g := actualS1NativeProductMetric (coordTensor H.g A.m) A.F
              IsOpen O∧y.val∈O∧O⊆B₁.O∧B₁.O⊆e.source∧
              κ∈B₁.J×ˢA.Z∧
              (∀ q∈B₁.J×ˢA.Z,ContDiffAt ℝ ∞ A.F.symm (A.F q))∧
              ContDiffAt ℝ ∞ h κ.2∧h κ.2=new y∧
              (∀ᶠ y' in 𝓝 y,new y'=h (e y'.val))∧
              ∃ m₀>0,∀ v : ActualS1NativeProductModel,‖v‖=1→
                g κ v v≤0→g κ v (1,0)≤0→m₀≤v.1-fderiv ℝ h κ.2 v.2)→
          ∃ (G' P' F' : Set H.outside),IsClosed G'∧IsOpen P'∧IsOpen F'∧G'=(P'∪F')ᶜ∧
            G'⊆W∪H.cutComponent x.val∧
            (∀ z : R,z.val∈W→(z.val∈G'↔time z=new (base z)))∧
            (∀ z∉W,z∈G'↔z∈H.cutComponent x.val)∧
            let S₁ := connectedComponentIn G' t₀
            IsClosed S₁∧Tail⊆S₁∧
            (∀ a b : H.outside,a∈S₁→b∈S₁→CausalIn H.g H.timeDirection H.outside a b→a=b)∧
            IsCompact (closure (actualS1OriginalInteriorLabels H (S₁\Tail)))∧
            (∀ z∈S₁,ActualS1LocalPhysicalSideClock H P' F' z)∧
            ActualS1CompleteMarkedMixedFiniteEdge H S₁ := by
  classical
  obtain ⟨R₀,Rh,noOld⟩:=
    ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_unchanged_old_cut_outside_the_same_working_band_has_no_finite_original_labelled_limit H x sides
  refine ⟨R₀,Rh,?_⟩
  intro Rcut RR C B G T p P E D τ Y old q₀ L V₀ V₁ LC LW Vo V₁o inside V₁L buf oldCore
  have native:=B.actual_its_fitted_true_smooth_cut_owns_the_whole_selected_finite_side_and_connected_separated_edge
  obtain ⟨ρ,ρp,R,base,time,lift,Ro,bC,tC,room,rest⟩:=
    native q₀ L V₀ V₁ LC LW Vo V₁o inside V₁L buf
  refine ⟨ρ,ρp,R,base,time,lift,Ro,bC,tC,room,?_⟩
  intro W
  obtain ⟨clW,pocket,cap,capC,capW,finish⟩:=rest
  refine ⟨clW,pocket,cap,capC,capW,?_⟩
  intro Tail t₀ tIn tCon tOld sep K Kc oldK height heightC closePrice rimPrice geom
  obtain ⟨G',P',F',cg,po,fo,cut,inOld,current,outside,Sclosed,inTail,ac,compact,clocks,label,_,lp,all,finite⟩:=
    finish Tail t₀ tIn tCon tOld sep K Kc oldK height heightC closePrice rimPrice geom
  refine ⟨G',P',F',cg,po,fo,cut,inOld,current,outside,?_⟩
  intro S₁
  refine ⟨Sclosed,inTail,ac,compact,clocks,?_⟩
  let Δ:=closure (actualS1OriginalInteriorLabels H S₁)∩{l|l.point∉H.outside}
  have noEndOld (l:ActualS1OriginalLabel H)
      (v:l∈closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val\W))) :
      l.point∈H.outside:=noOld Rcut RR B V₀ oldCore W pocket l v
  have cover:S₁⊆(S₁∩W)∪(H.cutComponent x.val\W):=by
    intro q qS
    by_cases h:q∈W
    · exact Or.inl ⟨qS,h⟩
    · exact Or.inr ⟨(outside q h).mp (connectedComponentIn_subset G' t₀ qS),h⟩
  have split:closure (actualS1OriginalInteriorLabels H S₁)⊆
      closure (actualS1OriginalInteriorLabels H (S₁∩W)) ∪
      closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val\W)):=by
    rw [←closure_union];apply closure_mono
    rintro l ⟨q,h,hp⟩
    exact (cover h).elim (fun s=>Or.inl ⟨q,s,hp⟩) (fun s=>Or.inr ⟨q,s,hp⟩)
  have keep(l:ActualS1OriginalLabel H)(hl:l∈Δ):
      l∈closure (actualS1OriginalInteriorLabels H (S₁∩W)):=
    (split hl.1).resolve_right (fun h=>hl.2 (noEndOld l h))
  have bounded:Δ⊆closure (actualS1OriginalInteriorLabels H (S₁\Tail)):=by
    intro l h
    apply closure_mono _ (keep l h)
    rintro u ⟨q,hq,hp⟩
    exact ⟨q,⟨hq.1,fun qt=>Set.disjoint_left.mp sep qt hq.2⟩,hp⟩
  apply H.actual_all_complete_native_finite_face_germs_of_one_actual_acausal_cut_give_its_intrinsic_mixed_edge S₁ ac
  · exact compact.of_isClosed_subset
      (isClosed_closure.inter (H.actualOutside_isOpen.isClosed_compl.preimage OriginalExteriorSideGerm.point_continuous)) bounded
  · intro l hl
    have rng:l∈range (Subtype.val∘label):=by rw [all];exact keep l hl
    obtain ⟨q,Q⟩:=rng
    have same:(label q).val=l:=Q
    have point:P q.val=l.point:=(lp q).2.symm.trans (congrArg OriginalExteriorSideGerm.point same)
    obtain ⟨_,y,e,_,_,_,_,_,_,A,_,exactSide⟩:=finite q
    have nonE:q.val∉E:=fun h=>hl.2 (point ▸ B.outside h)
    let face:ActualS1NativeTerminalFinitePhysicalFace H l.point (height y) (e y.val):=point ▸ A
    have faceEq:face.rho=A.rho:=other_end_native_mixed_mark_equal_point_keeps_the_actual_fitted_rho H A point
    refine ⟨height y,e y.val,face,?_⟩
    rw [faceEq]
    exact same ▸ exactSide nonE

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_the_fitted_new_native_terminal_of_the_genuine_original_radial_cut_owns_the_complete_compact_mixed_edge_and_both_original_corner_axes_through_its_own_rho
