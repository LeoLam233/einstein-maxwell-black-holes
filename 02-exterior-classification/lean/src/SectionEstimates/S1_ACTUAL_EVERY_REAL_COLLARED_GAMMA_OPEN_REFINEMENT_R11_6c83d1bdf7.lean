import TOD4_TOD5_S1_ACTUAL_THE_TRUE_COPIED_CLOCK_AND_WEAK_PRODUCTS_MEET_ON_ONE_NATIVE_PRESMOOTHING_ROOM_R5
import TOD4_TOD5_S1_ACTUAL_THE_SAME_RAW_OLD_LABEL_GRAPH_OWNS_ITS_TRUE_CLOSED_NATIVE_WEAK_PRICE_AT_EVERY_RETAINED_CONTACT_R8
import TOD4_TOD5_S1_ACTUAL_ONE_PRICED_CLOSED_PHYSICAL_ROOM_PAYS_OPEN_INWARD_SAMPLES_ON_ITS_SAME_GAP_R2
namespace EMClassification
open Set Filter Function Topology Metric MeasureTheory Tod4
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 18000000 in
/-- Every clipped contact of the *single original* weak graph
admits a genuine receiving room small enough for deformation.
The depth chart is selected from the true second-clock rooms;
the weak height and its local coordinates still come from the
existing labelled atlas. Over the actual refined open base
neighborhood every closed contact is read from precisely that
same weak height. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_every_native_gamma_contact_shrinks_inside_its_own_original_open_collar_and_keeps_both_clocks_on_all_true_samples
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let data := B.catalogue.data
    let G := data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let Past := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
    let Fut := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
    let Y : Set (Quotient T) := G.W∩closure D
    let I : Set G.Q := Subtype.val ⁻¹' (G.f '' (Subtype.val ⁻¹' C))
    ∀ (e : I→OpenPartialHomeomorph (Quotient T) SpaceModel),
    (∀ q : Y,∃ (i : I) (W : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T data.τ id D Past Fut E)
      (O : Set (Quotient T)),IsOpen O∧q.val∈O∧O⊆W.O∧W.O⊆(e i).source∧
      (∃ R : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T data.τ E Past Fut D (e i) W,
        ∀ z∈W.J×ˢR.Z,ContDiffAt ℝ ∞ R.F.symm (R.F z))∧
      ∀ y : Y,y.val∈O→G.Γ y=W.γ y.val) →
    ∀ {ι : Type*} (J : Finset ι) (A : ι→OpenPartialHomeomorph G.Q M) (m : ι→M)
      (U : ι→Set G.Q) (τ₂ : G.Q→ℝ),
    (∀ j∈J,IsOpen (U j) ∧ U j⊆(A j).source∧
      MapsTo P (closure (U j)) (extChartAt STModel (m j)).source∧EqOn P (A j) (A j).source) →
    (∀ j∈J,ContMDiffOn STModel RModel ∞ (τ₂∘(A j).symm) ((A j) '' U j)) →
    (∀ j∈J,∀ y∈U j,∀ v : SpaceTimeModel,
      let ep := extChartAt STModel (m j)
      let z := ep (G.π y.val)
      let g := H.actualS1AuxiliaryWrittenMetric G.V (m j)
      let g₁ := coordTensor H.g (m j)
      chartB g z v v=1→chartB g₁ z v v≤0→chartB g₁ z v (writtenTime G.V (m j) z)≤0→
        (1/2:ℝ)≤fderiv ℝ (τ₂∘(A j).symm∘ep.symm) z v) →
    ∀ (V : Set (Quotient T)),IsOpen V→V⊆interior G.W→
      ∀ q : Y,q.val∈V→(G.Γ q).val∈B.buffer→(G.Γ q).val∈⋃ j∈J,U j →
      ∃ (i : I)
        (W : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T data.τ id D Past Fut E)
        (R : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T data.τ E Past Fut D (e i) W)
        (O : Set (Quotient T)) (j : ι) (b a : ℝ)
        (d : SpaceModel) (s c ε₀ : ℝ),
        let f := e i
        let z := f q.val
        let u := W.h∘f.symm
        let C := R.Z∩{y|R.lo y≤R.hi y}
        let D' := R.Z∩{y|R.lo y<R.hi y}
        let w := (((τ₂∘(A j).symm)∘(extChartAt STModel (m j)).symm)∘H.rechart R.m (m j))∘R.F
        let g := actualS1NativeProductMetric (coordTensor H.g R.m) R.F
        let K := closedBall (u z,z) a
        let Samples := ball z s∩D'
        let Target := closedBall z c∩C
        j∈J ∧ IsOpen O∧q.val∈O∧O⊆W.O∧O⊆f.source∧O⊆V∧
        MapsTo f O (ball z c)∧ball z b⊆R.Z∧0<b∧0<a ∧
        (∀ s∈W.J×ˢR.Z,ContDiffAt ℝ ∞ R.F.symm (R.F s))∧
        (∀ y : Y,y.val∈O→G.Γ y=W.γ y.val)∧
        (∀ v∈ball z b∩C,∃ y : Y,
          y.val=f.symm v∧y.val∈V∧G.Γ y=W.γ y.val∧
          u v=data.τ (G.Γ y).val∧w (u v,v)=τ₂ (G.Γ y).val)∧
        K⊆W.J×ˢR.Z∧
        (∀ v∈K,ContDiffAt ℝ ∞ w v)∧
        (∀ v∈K,v.2∈C→w v=τ₂ (W.f v.1 (f.symm v.2))) ∧
        Nonempty (ActualS1NativePreSmoothingRoom u w g (ball z b∩C) (ball z b∩D') K)∧
        0<c∧c<s∧s<b∧0<ε₀∧IsOpen Samples∧IsCompact Target ∧
        Target⊆closure Samples∧closure Samples⊆ball z b∩C∧Samples⊆ball z b∩D'∧
        ∀ ε∈Ioo (0:ℝ) ε₀,∀ y∈Target,∀ h : SpaceModel,‖h‖≤ε→y+ε•d-h∈Samples := by
  classical
  intro data G T p P E D Past Fut Y I e atlas ι J A m U τ₂ charts smooth positive V VO VG q qV qB qC
  simp only [mem_iUnion] at qC
  obtain ⟨j,jJ,c⟩ := qC
  obtain ⟨i,W,O,Oo,qO,OW,WE,⟨R,Inv⟩,eq⟩ := atlas q
  have qW := OW qO
  have QE : q.val∈(e i).source := WE qW
  let z := e i q.val
  obtain ⟨y,Y',hy⟩ : q.val∈(e i).symm '' R.Z := R.Oread ▸ qW
  have ze : z=y := by change e i q.val=y; rw [←hy,(e i).right_inv (R.ZE Y')]
  have zZ : z∈R.Z := ze.symm ▸ Y'
  have gap : R.lo z≤R.hi z := (R.visible q.val qW).2.mp q.property.2
  have contact : W.f ((W.h∘(e i).symm) z) ((e i).symm z)=(G.Γ q).val := by
    change W.f (W.h ((e i).symm (e i q.val))) ((e i).symm (e i q.val))=(G.Γ q).val
    rw [(e i).left_inv QE,eq q qO]
    exact (W.contact q.val ⟨q.property.2,qW⟩).1.symm
  have gB : (W.γ ((e i).symm z)).val∈B.buffer := by
    change (W.γ ((e i).symm (e i q.val))).val∈B.buffer
    rwa [(e i).left_inv QE,←eq q qO]
  obtain ⟨b,b₀,bZ,L,Lip,AE⟩ :=
    R.actual_same_original_native_height_has_its_local_closed_Lipschitz_and_ae_weak_conormal_without_preassigning_any_horizon_jet
      Inv B.buffer B.buffer_open B.physical (fun _ Z=>B.outside Z) B.exact_in_buffer z zZ gap gB
  have Csrc : P (G.Γ q).val∈(extChartAt STModel (m j)).source := (charts j jJ).2.2.1 (subset_closure c)
  let wC := (charts j jJ)
  obtain ⟨d,d₀,a,a₀,dZ,src,wS,read,pack⟩ :=
    Tod4.ActualS1WrittenPhysicalWeakRoom.actual_one_true_clock_received_at_its_same_label_pays_the_entire_presmoothing_room
      H G.V G.Q G.π G.width G.VS R Inv (A j) (U j) wC.1 wC.2.1
      wC.2.2.2 (m j) τ₂ (smooth j jJ) (positive j jJ) z zZ gap
      (contact.symm ▸ c) (by rw [contact]; exact Csrc)
      ⟨b,b₀,bZ,L,Lip,AE⟩
  let f := e i
  let u := W.h∘f.symm
  let C := R.Z∩{w|R.lo w≤R.hi w}
  let D' := R.Z∩{w|R.lo w<R.hi w}
  let w := (((τ₂∘(A j).symm)∘(extChartAt STModel (m j)).symm)∘H.rechart R.m (m j))∘R.F
  let g := actualS1NativeProductMetric (coordTensor H.g R.m) R.F
  let K := closedBall (u z,z) a
  let O₀ := O∩V
  let N := f.target∩f.symm ⁻¹' O₀
  have NO : IsOpen N := f.continuousOn_symm.isOpen_inter_preimage f.open_target (Oo.inter VO)
  have zN : z∈N := ⟨f.map_source QE,by
    change f.symm (f q.val)∈O₀
    rw [f.left_inv QE]
    exact ⟨qO,qV⟩⟩
  obtain ⟨b,b₀,bN⟩ := Metric.isOpen_iff.mp NO z zN
  let B := min b d
  have B₀ : 0<B := lt_min b₀ d₀
  have Bd : ball z B⊆ball z d := ball_subset_ball (min_le_right _ _)
  have BZ : ball z B⊆R.Z := Bd.trans dZ
  have keep : ball z B⊆N := (ball_subset_ball (min_le_left _ _)).trans bN
  have HO : IsOpen D' := by
    have G' : R.Z∩(R.hi-R.lo) ⁻¹' Ioi (0:ℝ)=D' := by
      ext x
      simp [D',sub_pos]
    rw [←G']
    exact (R.hi_smooth.continuousOn.sub R.lo_smooth.continuousOn).isOpen_inter_preimage R.Zo isOpen_Ioi
  obtain ⟨R₀⟩ := pack
  let CS := ball z B∩C
  let DS := ball z B∩D'
  have incl : CS⊆ball z d∩C := inter_subset_inter Bd Subset.rfl
  have wi : DS⊆ball z d∩D' := inter_subset_inter Bd Subset.rfl
  have DSY : DS⊆CS := fun x X=>⟨X.1,X.2.1,(show R.lo x<R.hi x from X.2.2).le⟩
  have aeWeak := R₀.weak.filter_mono (ae_mono (Measure.restrict_mono wi le_rfl))
  have aeDom : ∀ᵐ x ∂((volume : Measure SpaceModel).restrict DS),x∈CS :=
    (ae_restrict_mem (μ:=(volume : Measure SpaceModel)) (isOpen_ball.inter HO).measurableSet).mono
      (fun _ X=>DSY X)
  let Price : ActualS1NativePreSmoothingRoom u w g CS DS K :=
    ⟨R₀.tube,R₀.tube_pos,R₀.c,R₀.c_pos,R₀.κ,R₀.κ_pos,R₀.L,R₀.C,R₀.value,R₀.clockColumn,
      R₀.uLip.mono incl,R₀.metricLip,(fun x X=>R₀.buffer x (incl X)),R₀.vertical,R₀.symmetric,
      R₀.futureCone,(fun x X=>R₀.second x (incl X)),aeDom.and (aeWeak.mono (fun _ X=>X.2))⟩
  have allSamples (v : SpaceModel) (Vp : v∈CS) :
      ∃ y : Y,y.val=f.symm v∧y.val∈V∧G.Γ y=W.γ y.val∧
        u v=data.τ (G.Γ y).val∧w (u v,v)=τ₂ (G.Γ y).val := by
    have V₀ : f.symm v∈O₀ := (keep Vp.1).2
    have vt : v∈f.target := (keep Vp.1).1
    have vW : f.symm v∈W.O := OW V₀.1
    have Cd : f.symm v∈closure D := by
      apply (R.visible _ vW).2.mpr
      rw [f.right_inv vt]
      exact Vp.2.2
    let y : Y := ⟨f.symm v,interior_subset (VG V₀.2),Cd⟩
    have gΓ : G.Γ y=W.γ y.val := eq y V₀.1
    have Yw : y.val∈closure D∩W.O := ⟨Cd,vW⟩
    have EΓ : (G.Γ y).val=W.f (u v) y.val := (congrArg Subtype.val gΓ).trans (W.contact _ Yw).1
    have Cu : u v∈W.J := R.heightInClock _ Yw
    have qK : (u v,v)∈K := Price.buffer v Vp (u v) (by simpa only [sub_self,abs_zero] using Price.tube_pos.le)
    have clock₁ : u v=data.τ (G.Γ y).val := by
      rw [EΓ]
      exact (W.motion _ vW _ Cu).2.1.symm
    have clock₂ : w (u v,v)=τ₂ (G.Γ y).val := by
      rw [EΓ]
      exact read (u v,v) qK Vp.2
    exact ⟨y,rfl,V₀.2,gΓ,clock₁,clock₂⟩
  obtain ⟨dir,s,c',ε₀,c₀,cs,sd,eps,SO,TC,TS,SC,SP,samples⟩ :=
    Tod4.ActualS1WrittenPhysicalWeakRoom.actual_the_same_priced_room_pays_a_compact_target_and_real_inward_open_sampling
      R q.val ⟨q.property.2,qW⟩ B B₀ BZ
  let O' := O₀∩(f.source∩f ⁻¹' ball z c')
  have OO : IsOpen O' := (Oo.inter VO).inter (f.continuousOn.isOpen_inter_preimage f.open_source isOpen_ball)
  have QO : q.val∈O' := ⟨⟨qO,qV⟩,QE,mem_ball_self c₀⟩
  exact ⟨i,W,R,O',j,B,a,dir,s,c',ε₀,jJ,OO,QO,fun _ h=>OW h.1.1,fun _ h=>h.2.1,
    fun _ h=>h.1.2,fun _ h=>h.2.2,BZ,B₀,a₀,Inv,fun _ v=>eq _ v.1.1,allSamples,
    src,wS,read,⟨Price⟩,c₀,cs,sd,eps,SO,TC,TS,SC,SP,samples⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_every_native_gamma_contact_shrinks_inside_its_own_original_open_collar_and_keeps_both_clocks_on_all_true_samples
