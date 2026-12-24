import TOD4_TOD5_S1_ACTUAL_ONE_NATIVE_GAMMA_BAND_AND_ITS_REAL_SMOOTHED_HEIGHT_PRODUCE_THE_DISTINGUISHED_CLOSED_ACAUSAL_CUT_R21
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_INTERIOR_WRITTEN_SECTION_GERM_SURVIVES_TAKING_ITS_DISTINGUISHED_COMPONENT_R4
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_CLOSED_FINITE_BAND_PRESERVES_ITS_WHOLE_LOCAL_PHYSICAL_EXTERIOR_ROOM_R4
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_NATIVE_CLOSED_BUFFER_CANNOT_LOSE_ANY_PART_OF_ITS_SELECTED_ORIGINAL_EXTERIOR_GERM
import TOD4_TOD5_S1_ACTUAL_THE_SELECTED_DOUBLE_LABEL_AND_THE_SAME_FINITE_ZERO_SHEET_GIVE_ONE_ORIGINAL_CONNECTED_HALF_ROOM_R3
import TOD4_TOD5_S1_ACTUAL_EITHER_TRUE_ORDINARY_LABEL_HAS_A_HALF_ROOM_OF_THE_SAME_SMOOTH_FINITE_SECTION_R3
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_FINITE_HALF_ROOM_BELONGS_ENTIRELY_TO_THE_DISTINGUISHED_CUT_AND_ITS_SEPARATED_EDGE_R4
import TOD4_TOD5_S1_ACTUAL_EVERY_OPEN_ORIGINAL_LABEL_NEIGHBOURHOOD_CONTAINS_A_TRUE_PERSISTENT_BRANCH_WINDOW_R3
import TOD6_OTHER_END_ACTUAL_PERSISTENT_ONE_BRANCH_DETECTS_WINDOW

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section

private theorem actualS1_returning_section_reads_the_exact_clock_fibre_in_its_own_native_writer
    {X : Type*} [TopologicalSpace X]
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))) (P F E : Set X)
    (W : ActualS1ShortClosedWeakRoom U φ r A τ id D P F E)
    (z : U) (y : Quotient (actualS1ShortLocalFlowSetoid U φ r A))
    (same : Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A) z=y) (Y : y∈W.O)
    (T : τ z.val∈W.J) : W.f (τ z.val) y=z.val := by
  let p := Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A)
  obtain ⟨R,Pb⟩ := W.repr y Y
  let b : U := ⟨W.f W.a y,R⟩
  obtain ⟨Z,rt,S,move⟩ := W.motion y Y (τ z.val) T
  let w : U := ⟨W.f (τ z.val) y,Z⟩
  have common : p b=p w := Quotient.sound
    (show (actualS1ShortLocalFlowSetoid U φ r A).r b w from ⟨τ z.val-W.a,S,move⟩)
  have pb : p b=y := Pb
  have pair : (p w,τ w.val)=(p z,τ z.val) :=
    Prod.ext (common.symm.trans (pb.trans same.symm)) rt
  exact congrArg Subtype.val
    (actualS1_true_short_class_and_clock_separate_the_labelled_source U φ r A τ clk pair)

private theorem actualS1_a_true_open_DOC_subtype_germ_is_one_ambient_DOC_germ
    {X : Type*} [TopologicalSpace X] {R : Set X} (RO : IsOpen R)
    (z : R) {P : X→Prop} (near : ∀ᶠ u in 𝓝 z,P u.val) :
    ∀ᶠ u in 𝓝 z.val,P u := by
  obtain ⟨N,sub,NO,Nz⟩ := mem_nhds_iff.mp near
  have V : IsOpen ((Subtype.val : R→X) '' N) := RO.isOpenMap_subtype_val N NO
  filter_upwards [V.eventually_mem (mem_image_of_mem (Subtype.val : R→X) Nz)] with y Y
  obtain ⟨u,U,rfl⟩ := Y
  exact sub U

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- All terminal data expressed over the original finite-band index.
The genuine ambient defining function is part of the same local room. -/
def ActualS1FittedNativeTerminalWithSeparatedEdgeAndSmoothInterior
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) : Prop :=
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
              (∃ D : Set SpaceModel,IsOpen D∧κ.2∈D∧ContDiffOn ℝ ∞ h D)∧h κ.2=new y∧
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
            (∀ z∈S₁,ActualS1CoorientedInteriorPhysicalGerm H S₁ z)∧
            let N := E∩P ⁻¹' ((Subtype.val : H.outside→M) '' (S₁∩W))
            ∃ label : ↥(closure N : Set G.Q)→G.K,
              Continuous label∧(∀ q,G.f (label q)=q.val.val∧(label q).val.point=P q.val)∧
              range (Subtype.val∘label)=closure (actualS1OriginalInteriorLabels H (S₁∩W))∧
              ∀ q : ↥(closure N : Set G.Q),∃ (z : G.U) (y : Y)
                (e : OpenPartialHomeomorph (Quotient T) SpaceModel),
                z.val=q.val∧p z=y.val∧τ z.val=new y∧q.val∈B.buffer∧
                y.val∈closure V₀∧(q.val∉E→y.val∈V₀)∧
                ∃ A : ActualS1NativeTerminalFinitePhysicalFace H (P q.val) (new y) (e y.val),
                  (∀ᶠ y' in 𝓝 y,new y'=A.height (e y'.val))∧
                  ((q.val∉E)→
                    let l := (label q).val
                    let Ed := closure (actualS1OriginalInteriorLabels H S₁)∩{l' | l'.point∉H.outside}
                    ∃ V U : Set M,IsOpen V∧V⊆H.outside∧l.germ=𝓝[V] l.point∧IsOpen U∧l.point∈U∧
                      (let W := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V
                       IsOpen W∧l∈W∧IsPreconnected (W∩Ed)) ∧
                      ∀ u : H.outside,u.val∈U∩V→(u∈S₁↔A.rho u.val=0))

set_option maxHeartbeats 39000000 in
/-- Carry a single genuine smoothed height of the original
Gamma back to the original DOC. The two physical clocks,
their compact closed band, the two artificial rim tests
and the cone test occur in that same original copy. The
distinguished component is selected by the genuine old
tail; its closed truncated separated lift is compact. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_its_fitted_true_smooth_cut_owns_the_selected_finite_side_and_connected_edge_and_all_open_smooth_interior_rooms
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C)  :
    ActualS1FittedNativeTerminalWithSeparatedEdgeAndSmoothInterior B := by
  unfold ActualS1FittedNativeTerminalWithSeparatedEdgeAndSmoothInterior
  classical
  intro G T p P E D τ Y old q₀ L V₀ V₁ LC LG V₀o V₁o inner VL buffer
  have hC : Continuous old :=
    B.catalogue.data.actual_old_clock_reads_one_continuous_height_on_the_same_closed_visible_base
  obtain ⟨bandA,a₀,_,F,FE,_,Fb,Fread,Fexact,_⟩ :=
    B.actual_a_true_compact_visible_native_core_has_a_real_closed_labelled_band_whose_DOC_limits_all_return_to_it L LC LG buffer
  obtain ⟨b,b₀,band⟩ :=
    B.actual_the_same_true_Gamma_opens_its_DOC_band_and_descends_the_old_and_new_heights_together L V₁ LC LG V₁o VL
  obtain ⟨d,d₀,rimTest⟩ := B.actual_the_same_genuine_signed_gamma_rims_preserve_both_clocks_on_the_entire_visible_band L (frontier V₀) LC LG
  obtain ⟨d₁,d₁₀,closedRim⟩ := B.actual_no_true_new_cut_limit_reaches_either_strictly_displaced_original_artificial_rim L LC LG
  let r := min bandA (min b (min d d₁))
  have r₀ : 0<r := lt_min a₀ (lt_min b₀ (lt_min d₀ d₁₀))
  have ra : r≤bandA := min_le_left _ _
  have rb : r≤b := (min_le_right bandA (min b (min d d₁))).trans (min_le_left b (min d d₁))
  have rdd : r≤min d d₁ := (min_le_right bandA (min b (min d d₁))).trans (min_le_right b (min d d₁))
  have rd : r≤d := rdd.trans (min_le_left _ _)
  have rd₁ : r≤d₁ := rdd.trans (min_le_right _ _)
  let ρ := r/2
  have ρ₀ : 0<ρ := half_pos r₀
  have ρr : ρ<r := half_lt_self r₀
  obtain ⟨R,base,time,lift,RO,BC,TC,OC,_,Rmem,read,sign,_⟩ := band r r₀ rb old hC
  have readTime (z : R) : time z=τ (lift z).val := (read z).2.2.2.1
  have readPoint (z : R) : P (lift z).val=z.val.val := (read z).2.2.2.2.2
  let W : Set H.outside := {v|∃ Z : v∈R,(base ⟨v,Z⟩).val∈V₀ ∧ |time ⟨v,Z⟩-old (base ⟨v,Z⟩)|<ρ}
  let Q := Quotient T
  let Kb : Set Q := L∩closure D
  let j (k : Kb) : Y := ⟨k.val,LG k.property.1,k.property.2⟩
  let Icap : Set ℝ := Icc (-bandA) bandA
  let _ : CompactSpace Icap := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace Kb := isCompact_iff_compactSpace.mp (LC.inter_right isClosed_closure)
  let cWrite : Icap×Kb→G.U := F
  let pc (v : Icap×Kb) : ℝ := v.1.val
  let bc (v : Icap×Kb) : Q := v.2.val
  let S : Set (Icap×Kb) := bc ⁻¹' closure V₀∩{v | |pc v|≤ρ}
  have pcC : Continuous pc := continuous_subtype_val.comp continuous_fst
  have bcC : Continuous bc := continuous_subtype_val.comp continuous_snd
  have SC : IsCompact S := ((isClosed_closure.preimage bcC).inter
    (isClosed_le pcC.abs continuous_const)).isCompact
  let Kcopy : Set G.Q := (Subtype.val∘cWrite) '' S
  have KC : IsCompact Kcopy := SC.image (continuous_subtype_val.comp FE.continuous)
  have KB : Kcopy⊆B.buffer := by
    rintro _ ⟨v,_,rfl⟩
    exact Fb ⟨F v,mem_range_self v,rfl⟩
  have timeF (v : Icap×Kb) : p (cWrite v)=v.2.val ∧ τ (cWrite v).val=old (j v.2)+pc v := Fread v
  have copy (v : H.outside) (Vv : v∈W) :
      ∃ l∈Kcopy∩E,P l=v.val := by
    obtain ⟨VR,VB,clock⟩ := Vv
    let z : R := ⟨v,VR⟩
    obtain ⟨py,byV,eZ,te,_,pZ⟩ := read z
    let k : Kb := ⟨(base z).val,VL byV,(base z).property.2⟩
    have jb : j k=base z := Subtype.ext rfl
    have m : |τ (lift z).val-old (j k)|<ρ := by
      rw [jb,←readTime z]
      exact clock
    have rm : |τ (lift z).val-old (j k)|≤bandA := m.le.trans ((ρr.le).trans ra)
    obtain ⟨z',Fz⟩ : lift z∈range F := (Fexact (lift z)).mpr ⟨k,py,abs_le.mp rm⟩
    have ZZ := timeF z'
    have kk : z'.2=k := Subtype.ext (ZZ.1.symm.trans ((congrArg p Fz).trans py))
    have zz : |pc z'|≤ρ := by
      have eq : τ (lift z).val-old (j k)=pc z' := by
        rw [←Fz,ZZ.2,kk]
        ring
      exact eq ▸ m.le
    have V' : bc z'∈closure V₀ := by
      change z'.2.val∈closure V₀
      rw [kk]
      exact subset_closure VB
    exact ⟨(lift z).val,⟨⟨z',⟨V',zz⟩,congrArg Subtype.val Fz⟩,eZ⟩,pZ⟩
  have liftLimit := B.actual_the_same_authentic_native_buffer_descends_the_open_DOC_and_keeps_its_own_compact_band_limits.2
    Kcopy KC KB W copy
  have WR : closure W⊆R := by
    intro v Vv
    obtain ⟨q,⟨Qk,Qe⟩,Eeq⟩ := liftLimit v Vv
    obtain ⟨z,Z,rfl⟩ := Qk
    have e' : |τ (cWrite z).val-old (j z.2)|<r := by
      rw [(timeF z).2,add_sub_cancel_left]
      exact Z.2.trans_lt ρr
    exact (Rmem v).mpr ⟨cWrite z,j z.2,(timeF z).1,inner Z.1,Qe,e',Eeq⟩
  let Lphys : Set M := P '' Kcopy
  have Lc : IsCompact Lphys := KC.image B.physical
  have pe := B.actual_the_same_authentic_native_buffer_descends_the_open_DOC_and_keeps_its_own_compact_band_limits.1
  have oldPocket (y : Y) (Yv : y.val∈V₀) (YE : (G.Γ y).val∈E) :
      (⟨P (G.Γ y).val,B.outside YE⟩ : H.outside)∈W := by
    let q : H.outside := ⟨P (G.Γ y).val,B.outside YE⟩
    have qR : q∈R := (Rmem q).mpr ⟨G.Γ y,y,G.Γp y,inner (subset_closure Yv),YE,
      by
        change |τ (G.Γ y).val-τ (G.Γ y).val|<r
        simpa only [sub_self,abs_zero] using r₀,rfl⟩
    let z : R := ⟨q,qR⟩
    obtain ⟨Pz,_,ZE,ZT,_,ZP⟩ := read z
    have lz : (⟨(lift z).val,ZE⟩ : E)=⟨(G.Γ y).val,YE⟩ := pe.injective (Subtype.ext ZP)
    have uz : lift z=G.Γ y := Subtype.ext (congrArg (fun l : E=>l.val) lz)
    have by0 : base z=y := Subtype.ext (Pz.symm.trans ((congrArg p uz).trans (G.Γp y)))
    refine ⟨qR,by0.symm ▸ Yv,?_⟩
    change |time z-old (base z)|<ρ
    rw [by0,readTime z,uz]
    change |τ (G.Γ y).val-τ (G.Γ y).val|<ρ
    simpa only [sub_self,abs_zero] using ρ₀
  have newB (z : H.outside) (Z : z∈W) : z.val∈Lphys := by
    obtain ⟨q,Q,E⟩ := copy z Z
    exact ⟨q,Q.1,E⟩
  refine ⟨ρ,ρ₀,R,base,time,lift,RO,BC,TC,fun z=>by
    obtain ⟨py,bV,eQ,te,_,pe⟩ := read z
    exact ⟨py,bV,eQ,te,pe⟩,WR,oldPocket,Lphys,Lc,newB,?_⟩
  intro Tail t₀ T₀ TC' TO TW K Kc oldB new newC acc rims price
  -- Total extensions use the original quotient fallback only outside R.
  let o (z : H.outside) : ℝ := if zr : z∈R then time ⟨z,zr⟩-old (base ⟨z,zr⟩) else 0
  let n (z : H.outside) : ℝ := if zr : z∈R then time ⟨z,zr⟩-new (base ⟨z,zr⟩) else 0
  let b' (z : H.outside) : Q := if zr : z∈R then (base ⟨z,zr⟩).val else q₀
  have oE (z : R) : o z.val=time z-old (base z) := dite_eq_left z.property
  have nE (z : R) : n z.val=time z-new (base z) := dite_eq_left z.property
  have bE (z : R) : b' z.val=(base z).val := dite_eq_left z.property
  have bc' : ContinuousOn b' R := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : R=>b' z.val)
    rw [funext bE]
    exact continuous_subtype_val.comp BC
  have oc' : ContinuousOn o R := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : R=>o z.val)
    rw [funext oE]
    exact OC
  have nc' : ContinuousOn n R := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : R=>n z.val)
    rw [funext nE]
    exact TC.sub (newC.comp BC)
  let W' := R∩b' ⁻¹' V₀∩{x | |o x|<ρ}
  have same : W'=W := by
    ext v
    constructor
    · rintro ⟨⟨VR,VB⟩,clock⟩
      exact ⟨VR,bE ⟨v,VR⟩ ▸ VB,oE ⟨v,VR⟩ ▸ clock⟩
    · rintro ⟨VR,VB,clock⟩
      have bb : b' v=(base ⟨v,VR⟩).val := bE ⟨v,VR⟩
      have oo : o v=time ⟨v,VR⟩-old (base ⟨v,VR⟩) := oE ⟨v,VR⟩
      refine ⟨⟨VR,?_⟩,?_⟩
      · change b' v∈V₀
        rw [bb]
        exact VB
      · change |o v|<ρ
        rw [oo]
        exact clock
  have openW : IsOpen W := by
    rw [←same]
    have Oclock : IsOpen {t : ℝ | |t|<ρ} := by
      have eq : {t : ℝ | |t|<ρ}=Metric.ball 0 ρ := by
        ext t
        simp [Metric.mem_ball,Real.dist_eq]
      rw [eq]
      exact Metric.isOpen_ball
    exact (oc'.mono inter_subset_left).isOpen_inter_preimage
      (bc'.isOpen_inter_preimage RO V₀o) Oclock
  have oldSide (z : H.outside) (Z : z∈W) :
      (o z<0↔z∈sides.past)∧(0<o z↔z∈sides.future) := by
    let a : R := ⟨z,Z.choose⟩
    rw [oE a]
    exact ⟨(sign a).1,(sign a).2.1⟩
  have baseClosed (z : H.outside) (Z : z∈closure W) : b' z∈closure V₀ := by
    by_contra H
    have C := bc'.continuousAt (RO.mem_nhds (WR Z))
    have O := C.tendsto (isClosed_closure.isOpen_compl.mem_nhds H)
    obtain ⟨p,iP,wP⟩ := mem_closure_iff_nhds.mp Z _ O
    obtain ⟨domain,Pv,_⟩ := wP
    exact iP (subset_closure ((bE ⟨p,domain⟩).symm ▸ Pv))
  have err (z : H.outside) (Z : z∈closure W) : |n z-o z|≤ρ/3 := by
    let a : R := ⟨z,WR Z⟩
    have closeY : (base a).val∈closure V₀ := bE a ▸ baseClosed z Z
    have A := acc (base a) closeY
    rw [oE a,nE a]
    rw [show time a-new (base a)-(time a-old (base a))=-(new (base a)-old (base a)) by ring,abs_neg]
    exact A
  have rim (z : H.outside) (Z : z∈closure W) (Fz : b' z∈frontier V₀) :
      (o z<0∧n z<0)∨(0<o z∧0<n z)∨n=ᶠ[𝓝 z]o := by
    let v : R := ⟨z,WR Z⟩
    obtain ⟨pY,yV,zE,timeR,small,_⟩ := read v
    have bound : |τ (lift v).val-old (base v)|≤d := by rw [←readTime v]; exact small.le.trans rd
    have rimBy (y : Y) (Y : y.val∈L) (F : y.val∈frontier V₀) :=
      (rims y Y F).imp id (fun P=>P.imp id And.left)
    rcases rimTest new rimBy (base v) (lift v) (VL yV) (bE v ▸ Fz) pY zE bound with ⟨A,B⟩|⟨A,B⟩|G₁
    · rw [oE v,nE v,timeR]
      exact Or.inl ⟨sub_neg.mpr A,sub_neg.mpr B⟩
    · rw [oE v,nE v,timeR]
      exact Or.inr (Or.inl ⟨sub_pos.mpr A,sub_pos.mpr B⟩)
    · refine Or.inr (Or.inr (actualS1_a_true_open_DOC_subtype_germ_is_one_ambient_DOC_germ RO v ?_))
      filter_upwards [BC.continuousAt.tendsto.eventually G₁] with u Q
      rw [oE u,nE u]
      exact congrArg (time u-·) Q
  let OldP := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
  let OldF := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
  have literal (e : OpenPartialHomeomorph Q SpaceModel)
      (B₁ : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T τ id D OldP OldF E)
      (A : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T τ E OldP OldF D e B₁)
      (z : G.U) (y : Y) (U : y.val∈B₁.O) (same : p z=y.val)
      (J : τ z.val∈B₁.J) (Z : e y.val∈A.Z) :
      let x := (τ z.val,e y.val)
      let a := extChartAt STModel A.m
      let F := A.F
      P z.val∈a.source∧x∈F.source∧F x=a (P z.val)∧
        F.symm (a (P z.val))=x∧ContDiffAt ℝ ∞ F x∧
        ChartTimelike (coordTensor H.g A.m) (writtenTime H.timeDirection A.m) (a (P z.val))
          (fderiv ℝ F x (1,0)) := by
    intro x a F
    have ex : y.val∈e.source := by
      obtain ⟨w,W,k⟩ : y.val∈e.symm '' A.Z := A.Oread ▸ U
      exact k ▸ e.map_target (A.ZE W)
    have one := actualS1_returning_section_reads_the_exact_clock_fibre_in_its_own_native_writer
      G.U G.φ G.r G.T τ B.catalogue.data.τ_read D OldP OldF E B₁ z y.val same U J
    obtain ⟨src,Fsm,eq,dom,b,db,future⟩ := A.native x ⟨J,Z⟩
    have res : B₁.f x.1 (e.symm x.2)=z.val := by
      change B₁.f (τ z.val) (e.symm (e y.val))=z.val
      rw [e.left_inv ex]
      exact one
    rw [res] at eq dom
    have ft : HasDerivAt (fun t : ℝ=>F (t,x.2)) (fderiv ℝ F x (1,0)) x.1 := by
      have L : HasDerivAt (fun t : ℝ=>(t,x.2)) (1,0) x.1 :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      exact (Fsm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ L
    have e' := ft.unique db
    have wanted : ChartTimelike (coordTensor H.g A.m) (writtenTime H.timeDirection A.m)
        (a (P z.val)) (fderiv ℝ F x (1,0)) := by
      rw [←eq,e']
      exact future
    exact ⟨dom,src,eq,by rw [←eq,F.left_inv src],Fsm,wanted⟩
  have cross (z : H.outside) (Z : z∈W) (zero : n z=0) :
      ActualS1LocalPhysicalSideClock H (W∩{u|n u<0}) (W∩{u|0<n u}) z ∧
      ActualS1InteriorWrittenSectionGerm H (W∩{u|n u=0}) z := by
    let v : R := ⟨z,Z.choose⟩
    let y := base v
    have tNew : time v=new y := by
      apply sub_eq_zero.mp
      exact nE v ▸ zero
    have yV : y.val∈V₀ := Z.choose_spec.1
    obtain ⟨e,B₁,A,O,h,Oo,yO,OW,_,native,inv,⟨D,Do,hD,SD⟩,height,readH,Cone⟩ :=
      price y (subset_closure yV)
    have hs : ContDiffAt ℝ ∞ h (e y.val) := SD.contDiffAt (Do.mem_nhds hD)
    let a := extChartAt STModel A.m
    let q (u : H.outside) := A.F.symm (a u.val)
    have atz (u : R) (uO : (base u).val∈O) (uJ : time u∈B₁.J) :
        let now := (time u,e (base u).val)
        u.val.val∈a.source∧now∈A.F.source∧A.F now=a u.val.val∧q u.val=now∧
        ContDiffAt ℝ ∞ A.F now∧
        ChartTimelike (coordTensor H.g A.m) (writtenTime H.timeDirection A.m) (a u.val.val)
          (fderiv ℝ A.F now (1,0)) := by
      obtain ⟨py,_,_,te,_,pe⟩ := read u
      have yW := OW uO
      obtain ⟨k,K,eq⟩ : (base u).val∈e.symm '' A.Z := A.Oread ▸ yW
      have kE : e (base u).val=k := by rw [←eq,e.right_inv (A.ZE K)]
      have Nu : τ (lift u).val∈B₁.J := by rw [←readTime u]; exact uJ
      have N := literal e B₁ A (lift u) (base u) yW py Nu (kE.symm ▸ K)
      simpa only [←readTime u,readPoint u] using N
    have VJ : time v∈B₁.J := tNew.symm ▸ native.1
    obtain ⟨src,qS,eq,exactQ,fS,dir⟩ := atz v yO VJ
    have newQ : q v.val=(new y,e y.val) := exactQ.trans (Prod.ext tNew rfl)
    have realTarget : a v.val.val∈A.F.target := eq ▸ A.F.map_source qS
    have invS : ContDiffAt ℝ ∞ A.F.symm (a v.val.val) := by
      rw [←eq,tNew]
      exact inv _ native
    have Tread : ∀ᶠ u in 𝓝 z,n u=(q u).1-h (q u).2 := by
      apply actualS1_a_true_open_DOC_subtype_germ_is_one_ambient_DOC_germ RO v
      filter_upwards [BC.continuousAt.tendsto.eventually
        (continuous_subtype_val.continuousAt.tendsto.eventually (Oo.eventually_mem yO)),
        TC.continuousAt.tendsto.eventually (B₁.Jo.eventually_mem VJ),
        BC.continuousAt.tendsto.eventually readH] with u U J Hh
      rw [nE u,(atz u U J).2.2.2.1,Hh]
    have Qv : A.F.symm ((extChartAt STModel A.m) z.val)=(time v,e (base v).val) := exactQ
    have QvNew : A.F.symm ((extChartAt STModel A.m) z.val)=(new y,e y.val) := newQ
    constructor
    · apply H.actualS1_true_blended_graph_margin_yields_the_original_strict_local_crossing_clock
        W openW n z Z zero A.m A.F h src realTarget invS
      · rw [Qv]
        exact fS
      · rw [QvNew]
        exact hs
      · rw [Qv]
        exact dir
      · exact Tread
      · rw [QvNew]
        exact Cone
    · let Room := B₁.J×ˢA.Z
      have RoomO : IsOpen Room := B₁.Jo.prod A.Zo
      have RoomS : Room⊆A.F.source := fun q Q=>(A.native q Q).1
      have forwardS : ContDiffOn ℝ ∞ A.F Room :=
        fun q Q=>(A.native q Q).2.1.contDiffWithinAt
      have inverseS : ContDiffOn ℝ ∞ A.F.symm (A.F '' Room) := by
        rintro _ ⟨q,Q,rfl⟩
        exact (inv q Q).contDiffWithinAt
      have qR : A.F.symm (a z.val)∈Room := by rw [QvNew]; exact native
      have qD : (A.F.symm (a z.val)).2∈D := by rw [QvNew]; exact hD
      have qzero : (A.F.symm (a z.val)).1=h (A.F.symm (a z.val)).2 := by
        rw [QvNew]
        exact height.symm
      refine ⟨A.m,A.F,Room,Room,D,h,src,realTarget,RoomO,qR,RoomS,forwardS,
        RoomO,qR,RoomS,inverseS,Do,qD,SD,qzero,?_⟩
      filter_upwards [Tread,openW.eventually_mem Z] with u R U
      change (u∈W∧n u=0)↔(q u).1=h (q u).2
      rw [and_iff_right U,R,sub_eq_zero]

  have WR' : closure W'⊆R := by rw [same]; exact WR
  have os' : ∀ z∈W',(o z<0↔z∈sides.past)∧(0<o z↔z∈sides.future) := by
    rw [same]
    exact oldSide
  have err' : ∀ z∈closure W',|n z-o z|≤ρ/3 := by rw [same]; exact err
  have rim' : ∀ z∈closure W',b' z∈frontier V₀→
      (o z<0∧n z<0)∨(0<o z∧0<n z)∨n=ᶠ[𝓝 z]o := by
    rw [same]
    exact rim
  obtain ⟨_ow,near'⟩ := actualS1_true_time_annulus_and_transverse_rim_prices_pay_original_side_agreement_near_the_whole_band_frontier
    R RO b' bc' V₀ V₀o ρ ρ₀ o n oc' nc' sides.past sides.future WR' os' err' rim'
  have near : ∀ z∈frontier W,∀ᶠ y in 𝓝 z,y∈W→
      (n y<0↔y∈sides.past)∧(0<n y↔y∈sides.future) := by
    rw [←same]
    exact near'
  obtain ⟨J,P',F',G',Jo,P'o,F'o,GC,cover,keep,_,cut,_,inside,unchanged,clock,acausal⟩ :=
    H.actualS1_gluing_the_actual_new_and_old_physical_clocks_keeps_the_exact_open_cover_and_records_where_new_points_can_occur
      W sides.past sides.future n openW sides.past_open sides.future_open sides.disjoint
      (nc'.mono (fun z Z=>WR (subset_closure Z))) near
      (H.actualS1_its_retained_original_old_cut_sides_already_have_their_actual_local_strict_physical_clocks x.val sides)
      (fun z Z zero=>(cross z Z zero).1)
  have back : (sides.past∪sides.future)ᶜ⊆H.cutComponent x.val := by
    intro z Z
    have U : z∈sides.past∪sides.future∪H.cutComponent x.val := by rw [sides.cover]; exact mem_univ _
    exact U.elim (fun I=>(Z I).elim) id
  have Gkeep := keep.trans (union_subset_union_right W back)
  have outside (z : H.outside) (Z : z∉W) : z∈G'↔z∈H.cutComponent x.val := by
    have zJ : z∈J := by
      have U : z∈W∪J := by rw [cover]; exact mem_univ _
      exact U.elim (fun U=>(Z U).elim) id
    refine ⟨fun A=>back (fun V=>V.elim ((unchanged z zJ).2.2.mp A).1 ((unchanged z zJ).2.2.mp A).2),?_⟩
    intro A
    exact (unchanged z zJ).2.2.mpr
      ⟨fun q=>Set.disjoint_left.mp sides.past_cut q A,fun q=>Set.disjoint_left.mp sides.future_cut q A⟩
  have TailG : Tail⊆G' := fun z Z=>(outside z (Set.disjoint_left.mp TW Z)).mpr (TO Z)
  obtain ⟨closed,kept,ac,Kcmp⟩ :=
    H.actualS1_the_actual_distinguished_acausal_component_has_its_original_tail_and_compact_truncated_labelled_closure
      G' W (H.cutComponent x.val) Tail GC t₀ T₀ TC' TailG Gkeep acausal Lphys K Lc Kc newB oldB
  let S₁ := connectedComponentIn G' t₀
  have oldSides (z : H.outside) : z∉sides.past∧z∉sides.future↔z∈H.cutComponent x.val := by
    refine ⟨fun B=>back (fun V=>V.elim B.1 B.2),fun Z=>?_⟩
    exact ⟨fun q=>Set.disjoint_left.mp sides.past_cut q Z,fun q=>Set.disjoint_left.mp sides.future_cut q Z⟩
  have smoothInterior (z : H.outside) (Z : z∈S₁) : ActualS1CoorientedInteriorPhysicalGerm H S₁ z := by
    have Gz : z∈G' := connectedComponentIn_subset G' t₀ Z
    have where' : z∈W∪J := by rw [cover]; exact mem_univ _
    have E : ActualS1InteriorWrittenSectionGerm H G' z := by
      rcases where' with B|B
      · apply (cross z B ((inside z B).2.2.mp Gz)).2.congr
        filter_upwards [openW.eventually_mem B] with u U
        exact ((inside u U).2.2).trans (and_iff_right U).symm
      · have C : z∈H.cutComponent x.val := (oldSides z).mp ((unchanged z B).2.2.mp Gz)
        apply (H.actualS1_same_original_old_cut_component_has_a_whole_smooth_written_graph_germ x.val z C).congr
        filter_upwards [Jo.eventually_mem B] with u U
        exact ((unchanged u U).2.2).trans (oldSides u)
    obtain ⟨nearGraph,nearG⟩ := E.connectedComponent_with_same_local_set (o:=t₀) Z
    obtain ⟨O,d,Oo,Oz,_,dS,dSides,dGrow⟩ := clock z Gz
    refine ⟨nearGraph,O,d,Oo,Oz,dS,dGrow,?_⟩
    filter_upwards [nearG,continuous_subtype_val.continuousAt.tendsto.eventually (Oo.eventually_mem Oz)]
      with u Gu U
    rw [Gu,cut]
    change (¬(u∈P'∨u∈F'))↔d u.val=0
    rw [←(dSides u U).1,←(dSides u U).2]
    exact ⟨fun a=>le_antisymm (le_of_not_gt (fun b=>a (Or.inr b))) (le_of_not_gt (fun b=>a (Or.inl b))),
      fun a=>by rw [a]; simp⟩

  have onGraph (z : R) (Z : z.val∈W) : z.val∈G'↔time z=new (base z) :=
    ((inside z.val Z).2.2).trans (by rw [nE z,sub_eq_zero])
  obtain ⟨_,_,lbl,native,lp,full⟩ :=
    B.actual_the_complete_selected_new_cut_closure_reads_its_own_original_compact_copied_graph
      Kcopy KC KB (S₁∩W) (fun z Z=>copy z Z.2)
  let C₀ : Set G.Q := E∩P ⁻¹' ((Subtype.val : H.outside→M) '' (S₁∩W))
  let G0 : Set (Icap×Kb) := S∩{v|old (j v.2)+pc v=new (j v.2)}
  have jC : Continuous j := continuous_subtype_val.subtype_mk _
  have eqClosed : IsClosed {v : Icap×Kb|old (j v.2)+pc v=new (j v.2)} :=
    isClosed_eq ((((hC.comp jC).comp continuous_snd).add pcC))
      ((newC.comp jC).comp continuous_snd)
  have G0c : IsCompact G0 := SC.inter_right eqClosed
  let ExactGraph : Set G.Q := (Subtype.val∘cWrite) '' G0
  have graphC : IsCompact ExactGraph := G0c.image (continuous_subtype_val.comp FE.continuous)
  have labelsInGraph : C₀⊆ExactGraph := by
    rintro q ⟨QE,⟨v,Vv,pq⟩⟩
    let vR : R := ⟨v,Vv.2.choose⟩
    obtain ⟨Vy,_,ZE,TV,_,PV⟩ := read vR
    have real : (⟨q,QE⟩ : E)=⟨(lift vR).val,ZE⟩ :=
      pe.injective (Subtype.ext (pq.symm.trans PV.symm))
    have QZ : q=(lift vR).val := congrArg Subtype.val real
    obtain ⟨t,⟨tK,tE⟩,tP⟩ := copy v Vv.2
    obtain ⟨s,Sb,st⟩ := tK
    have sameCopy : (⟨t,tE⟩ : E)=⟨(lift vR).val,ZE⟩ :=
      pe.injective (Subtype.ext (tP.trans PV.symm))
    have tz : t=(lift vR).val := congrArg Subtype.val sameCopy
    have sZ : (cWrite s).val=(lift vR).val := st.trans tz
    have kEqual : j s.2=base vR := Subtype.ext
      ((timeF s).1.symm.trans ((congrArg p (Subtype.ext sZ)).trans Vy))
    have became : time vR=new (base vR) :=
      (onGraph vR Vv.2).mp (connectedComponentIn_subset G' t₀ Vv.1)
    have tg : old (j s.2)+pc s=new (j s.2) := by
      rw [←(timeF s).2,sZ,←readTime vR,kEqual]
      exact became
    exact ⟨s,⟨Sb,tg⟩,st.trans (tz.trans QZ.symm)⟩
  have allClosed : closure C₀⊆ExactGraph := closure_minimal labelsInGraph graphC.isClosed
  let CR : Set (Icap×Kb) := (Subtype.val∘cWrite) ⁻¹' C₀
  have crLift : C₀⊆(Subtype.val∘cWrite) '' closure CR := by
    intro z Z
    obtain ⟨w,_,E⟩ := labelsInGraph Z
    have Ws : (Subtype.val∘cWrite) w∈C₀ := by rw [E]; exact Z
    exact ⟨w,subset_closure (show w∈CR from Ws),E⟩
  have crClosed : IsClosed ((Subtype.val∘cWrite) '' closure CR) :=
    (isClosed_closure.isCompact.image (continuous_subtype_val.comp FE.continuous)).isClosed
  have crAll := closure_minimal crLift crClosed
  have crTime : Continuous (τ∘Subtype.val∘cWrite) := by
    have Eq : τ∘Subtype.val∘cWrite = (fun v : Icap×Kb=>old (j v.2)+pc v) :=
      funext (fun v=>(timeF v).2)
    rw [Eq]
    exact ((hC.comp jC).comp continuous_snd).add pcC
  refine ⟨G',P',F',GC,P'o,F'o,cut,Gkeep,onGraph,outside,closed,kept,ac,Kcmp,
    (fun z Z=>clock z (connectedComponentIn_subset G' t₀ Z)),smoothInterior,lbl,native,lp,full,?_⟩
  intro q
  obtain ⟨w,⟨wS,wN⟩,aQ⟩ := allClosed q.property
  let z := cWrite w
  let y := j w.2
  have yL : y.val∈L := w.2.property.1
  have st : τ z.val=new y := (timeF w).2.trans wN
  obtain ⟨e,B₁,A,O,h,Oo,yO,OW,eS,fit,inv,⟨Dₕ,Dₕo,yDₕ,hS⟩,height,gh,μ,μ₀,Cone⟩ := price y wS.1
  have Sh : ContDiffAt ℝ ∞ h (e y.val) := hS.contDiffAt (Dₕo.mem_nhds yDₕ)
  let a := extChartAt STModel A.m
  let ξ := (new y,e y.val)
  have readZ : τ z.val∈B₁.J := st.symm ▸ fit.1
  have Gz := literal e B₁ A z y (OW yO) (timeF w).1 readZ fit.2
  have zp : z.val=q.val := aQ
  have pBuf : q.val∈B.buffer := zp ▸ (KB ⟨w,wS,rfl⟩)
  have inWorking (notE : q.val∉E) : y.val∈V₀ := by
    by_contra notV
    have Yfr : y.val∈frontier V₀ := ⟨wS.1,fun H=>notV (interior_subset H)⟩
    obtain ⟨w',w'C,w'E⟩ := crAll q.property
    have eqw : w'=w := FE.isEmbedding.injective (Subtype.ext (w'E.trans zp.symm))
    have ca : w∈closure CR := eqw ▸ w'C
    have dt : |τ (cWrite w).val-old (j w.2)|≤d₁ := by
      rw [(timeF w).2,add_sub_cancel_left]
      exact wS.2.trans ((ρr.le).trans rd₁)
    have sides' := closedRim cWrite (j∘Prod.snd) (jC.comp continuous_snd) crTime
      (fun p=>(timeF p).1) CR (fun p H=>H.1) w ca yL dt
    rcases rims y yL Yfr with past|fut|stable
    · obtain ⟨l,leq,lPast,up⟩ := past
      have bad : new y≤old y := st ▸ sides'.1 l leq lPast
      exact (not_lt_of_ge bad) up
    · obtain ⟨l,leq,lFut,down⟩ := fut
      exact (not_lt_of_ge (st ▸ (sides'.2 l leq lFut))) down
    · have narrow : new y=old y := stable.1.eq_of_nhds
      have eqZ : z=G.Γ y :=
        actualS1_true_short_class_and_clock_separate_the_labelled_source G.U G.φ G.r G.T τ
          B.catalogue.data.τ_read (Prod.ext ((timeF w).1.trans (G.Γp y).symm) (st.trans narrow))
      have physical : P q.val∈H.outside := by rw [←zp,eqZ]; exact stable.2
      have qCE : q.val∈closure E := closure_mono inter_subset_left q.property
      exact notE (B.exact_in_buffer q.val ⟨pBuf,qCE⟩ physical)
  have real : (τ z.val,e y.val)=ξ := Prod.ext st rfl
  rw [real,zp] at Gz
  obtain ⟨src,xF,write,back,smooth,dir⟩ := Gz
  have tgt : a (P q.val)∈A.F.target := write ▸ A.F.map_source xF
  have ino : ContDiffAt ℝ ∞ A.F.symm (a (P q.val)) := write ▸ inv _ fit
  have atZero : (A.F.symm (a (P q.val))).1=h (A.F.symm (a (P q.val))).2 := by
    rw [back]
    exact height.symm
  have Sh' : ContDiffAt ℝ ∞ h (A.F.symm (a (P q.val))).2 := back.symm ▸ Sh
  have Sf' : ContDiffAt ℝ ∞ A.F (A.F.symm (a (P q.val))) := back.symm ▸ smooth
  have d' : ChartTimelike (coordTensor H.g A.m) (writtenTime H.timeDirection A.m) (a (P q.val))
      (fderiv ℝ A.F (A.F.symm (a (P q.val))) (1,0)) := back.symm ▸ dir
  obtain ⟨r,Sr,zero,Zr,Rv,Rk⟩ :=
    H.actualS1_the_true_native_cone_margin_at_its_same_finite_face_pays_the_ambient_zero_germ_and_original_null_sign
      (P q.val) A.m src A.F h tgt atZero ino Sf' Sh' d' μ μ₀ (by rw [back]; exact Cone)
  let face : ActualS1NativeTerminalFinitePhysicalFace H (P q.val) (new y) (e y.val) :=
    ⟨A.m,A.F,src,tgt,xF,write,back,ino,smooth,h,r,height,Sh,Sr,zero,Zr,Rv,Rk⟩
  refine ⟨z,y,e,zp,(timeF w).1,st,pBuf,wS.1,inWorking,face,gh,?_⟩
  intro nonE l Ed
  have lp₀ : l.point=P q.val := (lp q).2
  have pc₀ : P (cWrite w).val=l.point := (congrArg P zp).trans lp₀.symm
  have vl : V₀⊆L := fun _ Y=>VL (inner (subset_closure Y))
  have extract := B.actualS1_the_finite_copied_graph_has_one_real_open_DOC_room_with_exact_limits_and_its_own_smooth_zero_read
  unfold ActualS1FiniteNativeWholeRoomConclusion at extract
  obtain ⟨N₀,R₀,N₀o,N₀p,R₀o,_,closeR,nearly,writesR⟩ :=
    extract L V₀ LC LG V₀o vl bandA ρ ρ₀ (ρr.le.trans ra) cWrite FE.continuous
      (fun u=>Fb ⟨F u,mem_range_self u,rfl⟩) timeF w (inWorking nonE)
      new st (acc y wS.1) e B₁ A O h Oo yO OW eS fit gh
  have lpN : l.point∈N₀ := pc₀ ▸ N₀p
  obtain ⟨N₁,V,Vother,N₁o,_,_,VE,pers,lWin,_⟩ :=
    H.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch
      l univ N₀ isOpen_univ (mem_univ _) N₀o lpN
  let Win₁ : Set (ActualS1OriginalLabel H) := OriginalExteriorSideGerm.sideWindow N₁ V
  obtain ⟨branch,bV,_⟩ := pers l.point lWin.1
  have Vo : IsOpen V := bV ▸ branch.pos_open
  have Win₁o : IsOpen Win₁ := OriginalExteriorSideGerm.isOpen_side_window N₁ V N₁o Vo
  have lV : l.germ=𝓝[V] l.point :=
    (original_actual_persistent_one_branch_detects_same_side_window H.outside N₁ V
      (fun u U=>by
        obtain ⟨A',hA,_⟩ := pers u U
        exact ⟨A',Or.inl hA.symm⟩) l lWin).2
  have wc : w∈closure CR := by
    obtain ⟨u,U,H⟩ := crAll q.property
    have E : u=w := FE.isEmbedding.injective (Subtype.ext (H.trans zp.symm))
    exact E ▸ U
  let Xcl := closure CR
  let wc' : Xcl := ⟨w,wc⟩
  have Cp : Continuous (Subtype.val∘cWrite : (Icap×Kb)→G.Q) :=
    continuous_subtype_val.comp FE.continuous
  let ι (u : Xcl) : ↥(closure C₀) :=
    ⟨(cWrite u.val).val,closure_mono (image_preimage_subset _ _)
      (image_closure_subset_closure_image Cp ⟨u.val,u.property,rfl⟩)⟩
  have ιC : Continuous ι := (Cp.comp continuous_subtype_val).subtype_mk _
  have ιzero : ι wc'=q := Subtype.ext zp
  let label' (u : Xcl) : ActualS1OriginalLabel H := (lbl (ι u)).val
  have lC : Continuous label' := continuous_subtype_val.comp (native.comp ιC)
  have l0 : label' wc'=l := congrArg (fun y=> (lbl y).val) ιzero
  have lNear : ∀ᶠ u in 𝓝 wc',label' u∈Win₁ := lC.continuousAt.tendsto
    (Win₁o.mem_nhds (l0.symm ▸ lWin))
  have incl : Tendsto (Subtype.val : Xcl→Icap×Kb) (𝓝 wc') (𝓝 w) :=
    continuous_subtype_val.continuousAt.tendsto
  have rNear : ∀ᶠ u : Xcl in 𝓝 wc',(cWrite u.val).val∈E→P (cWrite u.val).val∈R₀ :=
    incl.eventually nearly
  have dense : wc'∈closure ((Subtype.val : Xcl→Icap×Kb) ⁻¹' CR) := by
    apply mem_closure_iff_nhds.mpr
    intro U UN
    rw [nhds_subtype_eq_comap] at UN
    obtain ⟨Z,ZN,inZ⟩ := mem_comap.mp UN
    obtain ⟨u,U,W⟩ := mem_closure_iff_nhds.mp wc Z ZN
    exact ⟨⟨u,subset_closure W⟩,inZ U,W⟩
  have Vcontact : l.point∈closure (V∩R₀) := by
    apply mem_closure_iff_nhds.mpr
    intro N Np
    have cob : Continuous (P∘Subtype.val∘cWrite∘(Subtype.val : Xcl→Icap×Kb)) :=
      B.physical.comp (Cp.comp continuous_subtype_val)
    have cob0 : (P∘Subtype.val∘cWrite∘(Subtype.val : Xcl→Icap×Kb)) wc'=l.point := pc₀
    have Xn : ∀ᶠ u : Xcl in 𝓝 wc',P (cWrite u.val).val∈N :=
      cob.continuousAt.tendsto.eventually (cob0.symm ▸ Np)
    obtain ⟨u,U,uCR⟩ := mem_closure_iff_nhds.mp dense _
      (inter_mem Xn (inter_mem lNear rNear))
    have uE : (cWrite u.val).val∈E := uCR.1
    have pV : P (cWrite u.val).val∈V := by
      have po : (label' u).point∈H.outside := (lp (ι u)).2.symm ▸ B.outside uE
      have newV : V∈(label' u).germ := U.2.1.2
      rw [original_exterior_interior_all_label_filters_are_actual_nhds H.outside (label' u) po] at newV
      have labelPoint : (label' u).point=P (cWrite u.val).val := (lp (ι u)).2
      rw [←labelPoint]
      exact mem_of_mem_nhds newV
    exact ⟨P (cWrite u.val).val,U.1,pV,U.2.2 uE⟩
  obtain ⟨U₁,U₁o,U₁p,U₁sub,whole⟩ :=
    actualS1_selected_original_persistent_label_chooses_its_whole_native_DOC_side
      H.outside l V Vother N₀ R₀ N₁ N₀o lpN N₁o lWin.1 R₀o
      (pers l.point lWin.1) (fun u U C=>closeR u ⟨U.2,U.1⟩ C) Vcontact
  let Kphys : Set M := {u | ∃ v : SpaceModel,(h v,v)∈A.F.source∧A.F (h v,v)=a u}
  have Zero : ∀ᶠ u in 𝓝 l.point,r u=0↔u∈Kphys := lp₀.symm ▸ Zr
  obtain ⟨U₂,Uz,U₂o,U₂p⟩ := mem_nhds_iff.mp Zero
  let Need := U₁∩U₂
  have need : Need∈𝓝 l.point := (U₁o.inter U₂o).mem_nhds ⟨U₁p,U₂p⟩
  have nDOC : l.point∉H.outside := by
    intro E'
    have D' : P q.val∈H.outside := by rw [←lp₀]; exact E'
    exact nonE (B.exact_in_buffer q.val ⟨pBuf,closure_mono inter_subset_left q.property⟩ D')
  have clDOC := original_actual_side_germ_base_point_in_exterior_closure H.outside l
  have which : l.point∈H.HplusClosed∨l.point∈H.HminusClosed := by
    let P₀ := chronoPast H.g H.timeDirection H.saturatedEnd
    let F₀ := chronoFuture H.g H.timeDirection H.saturatedEnd
    have out : H.outside=P₀∩F₀ := rfl
    have pC : l.point∈closure P₀ := closure_mono (show H.outside⊆P₀ by rw [out];exact inter_subset_left) clDOC
    have fC : l.point∈closure F₀ := closure_mono (show H.outside⊆F₀ by rw [out];exact inter_subset_right) clDOC
    by_cases Q : l.point∈P₀
    · refine Or.inr ⟨fC,?_⟩
      intro HF
      apply nDOC
      change l.point∈P₀∩F₀
      exact ⟨Q,interior_subset HF⟩
    · exact Or.inl ⟨pC,fun H=>Q (interior_subset H)⟩
  have Rs : ContMDiffAt STModel RModel ∞ r l.point := lp₀.symm ▸ Sr
  have rz : r l.point=0 := lp₀.symm ▸ zero
  have rk : ∀ v : TVec l.point,v≠0→mfderiv STModel RModel r l.point v=0→0<H.g l.point v v := by
    rw [lp₀]
    exact Rk
  have half : ∃ side : Set M, ∃ M' : ActualS1FiniteHalfRoom l.point Kphys side,
      M'.U⊆Need∧(∀ u∈M'.U,u∈V↔u∈side) := by
    have ordinary (So : (l.point∈H.HplusClosed∧l.point∉H.HminusClosed)∨
        (l.point∈H.HminusClosed∧l.point∉H.HplusClosed)) :
        ∃ side : Set M,∃ M' : ActualS1FiniteHalfRoom l.point Kphys side,
          M'.U⊆Need∧(∀ u∈M'.U,u∈V↔u∈side) := by
      have lE := H.other_end_actual_ordinary_label_is_single_exterior_germ l So
      have G : ∀ᶠ u in 𝓝 l.point,(u∈V)=(u∈H.outside) :=
        nhdsWithin_eq_iff_eventuallyEqSet.mp (lV.symm.trans lE)
      let newG := Need∩{u | u∈V↔u∈H.outside}
      have newN : {u | u∈V↔u∈H.outside}∈𝓝 l.point := G.mono (fun _ E=>Iff.of_eq E)
      have ng : newG∈𝓝 l.point := inter_mem need newN
      obtain ⟨_,M',MS⟩ :=
        H.actualS1_each_ordinary_finite_label_returns_the_same_smooth_section_with_its_one_true_active_half_room
          l So Kphys r Rs rz Zero rk newG ng
      exact ⟨H.outside,M',MS.trans inter_subset_left,fun u U=>(MS U).2⟩
    rcases which with hp|hm
    · by_cases hm : l.point∈H.HminusClosed
      · obtain ⟨side,_,_,_,M',Precise⟩ :=
          H.actualS1_the_selected_original_double_label_owns_a_full_connected_half_room_of_the_same_smooth_finite_cut
            l hp hm Kphys r Rs rz Zero rk V lV Need need
        exact ⟨side,M',Precise⟩
      · exact ordinary (Or.inl ⟨hp,hm⟩)
    · by_cases hp : l.point∈H.HplusClosed
      · obtain ⟨side,_,_,_,M',Precise⟩ :=
          H.actualS1_the_selected_original_double_label_owns_a_full_connected_half_room_of_the_same_smooth_finite_cut
            l hp hm Kphys r Rs rz Zero rk V lV Need need
        exact ⟨side,M',Precise⟩
      · exact ordinary (Or.inr ⟨hm,hp⟩)
  obtain ⟨side,M',MS,sideEq⟩ := half
  have mapV' (u : H.outside) (U : u.val∈M'.U∩V) : u∈G'↔u.val∈Kphys := by
    have uR₀ : u.val∈R₀ := whole ⟨U.2,(MS U.1).1⟩
    obtain ⟨z',y',py,yV,eZ,hgt,Pz,readK⟩ := writesR u.val uR₀
    have R' : u∈R := (Rmem u).mpr ⟨z',y',py,inner (subset_closure yV),eZ,hgt.trans ρr,Pz⟩
    let v : R := ⟨u,R'⟩
    obtain ⟨bl,_,le,TL,_,PL⟩ := read v
    have Lsame : (⟨(lift v).val,le⟩ : E)=⟨z'.val,eZ⟩ :=
      pe.injective (Subtype.ext (PL.trans Pz.symm))
    have eqLift : lift v=z' := Subtype.ext (congrArg (fun l : E=>l.val) Lsame)
    have baseY : base v=y' := Subtype.ext (bl.symm.trans ((congrArg p eqLift).trans py))
    have aW : u∈W := by
      refine ⟨R',?_,?_⟩
      · change (base v).val∈V₀
        rw [baseY]
        exact yV
      · change |time v-old (base v)|<ρ
        rw [baseY,readTime v,eqLift]
        exact hgt
    have verdict : u∈G'↔time v=new (base v) := onGraph v aW
    rw [baseY,readTime v,eqLift] at verdict
    exact verdict.trans readK.symm
  have lmem : l∈range (Subtype.val∘lbl) := mem_range_self q
  have lSmall : l∈closure (actualS1OriginalInteriorLabels H (S₁∩W)) := full ▸ lmem
  have lFull : l∈closure (actualS1OriginalInteriorLabels H S₁) :=
    closure_mono (preimage_mono (image_mono inter_subset_left)) lSmall
  have first : t₀∈G' := TailG T₀
  have refineU : M'.U⊆N₁ := MS.trans (inter_subset_left.trans (U₁sub.trans inter_subset_right))
  obtain ⟨Uo',l'W,part,graphS,_⟩ :=
    H.actualS1_the_same_local_half_room_is_the_distinguished_component_and_gives_one_connected_open_room_of_its_separated_finite_edge
      G' GC t₀ first l Kphys side V Vother M' Vo VE (fun u U=>pers u (refineU U)) lWin.2 sideEq mapV' lFull
  refine ⟨V,M'.U,Vo,VE,lV,M'.open_U,M'.center,⟨Uo',l'W,part⟩,?_⟩
  intro u U
  exact (graphS u U).trans ((Uz ((MS U.1).2)).symm)

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_its_fitted_true_smooth_cut_owns_the_selected_finite_side_and_connected_edge_and_all_open_smooth_interior_rooms
