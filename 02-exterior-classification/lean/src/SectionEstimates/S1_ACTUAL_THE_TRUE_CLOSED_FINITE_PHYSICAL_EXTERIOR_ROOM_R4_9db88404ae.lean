import TOD4_TOD5_S1_ACTUAL_THE_COMPLETE_TRUNCATED_NEW_CUT_CLOSURE_LIFTS_INTO_ITS_SAME_COMPACT_COPIED_GRAPH_WITHOUT_MERGING_FINITE_LABELS_R4
import TOD4_TOD5_S1_ACTUAL_THE_SAME_GAMMA_BAND_IS_OPEN_IN_THE_ORIGINAL_DOC_AND_READS_BOTH_ITS_CLOCKS_BY_THE_NATIVE_INVERSE_R9

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology ContDiff Manifold
noncomputable section

private theorem actualS1_the_exact_face_writer_recovers_the_true_short_class_and_written_clock
    {X : Type*} [TopologicalSpace X] (U : Set X) (φ : ℝ×X→X) (r : ℝ)
    (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))) (P F E : Set X)
    (W : ActualS1ShortClosedWeakRoom U φ r A τ id D P F E)
    (q : U) (y : Quotient (actualS1ShortLocalFlowSetoid U φ r A))
    (same : Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A) q=y)
    (Y : y∈W.O) (T : τ q.val∈W.J) : W.f (τ q.val) y=q.val := by
  let p := Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A)
  obtain ⟨b₀,bread⟩ := W.repr y Y
  obtain ⟨f₀,ft,fdom,mov⟩ := W.motion y Y (τ q.val) T
  let b : U := ⟨W.f W.a y,b₀⟩
  let f : U := ⟨W.f (τ q.val) y,f₀⟩
  have move : p b=p f := Quotient.sound
    (show (actualS1ShortLocalFlowSetoid U φ r A).r b f from ⟨τ q.val-W.a,fdom,mov⟩)
  have pair : (p f,τ f.val)=(p q,τ q.val) := Prod.ext (move.symm.trans (bread.trans same.symm)) ft
  exact congrArg Subtype.val
    (actualS1_true_short_class_and_clock_separate_the_labelled_source U φ r A τ clk pair)

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

def ActualS1FiniteNativeWholeRoomConclusion
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C)  : Prop :=
    let G := B.catalogue.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let τ := B.catalogue.data.τ
    let Y : Set (Quotient T) := G.W∩closure D
    let old := fun y : Y=>τ (G.Γ y).val
    let Past := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
    let Fut := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
    ∀ (L V₀ : Set (Quotient T)), IsCompact L→∀ (LO : L⊆G.W),IsOpen V₀→V₀⊆L→
      ∀ (a ρ : ℝ),0<ρ→ρ≤a→
        let I := Icc (-a) a
        let K := L∩closure D
        ∀ (c : I×K→G.U),Continuous c→
          (∀ w,(c w).val∈B.buffer)→
          (∀ w,p (c w)=w.2.val ∧ τ (c w).val=old ⟨w.2.val,LO w.2.property.1,w.2.property.2⟩+w.1.val) →
        ∀ (w₀ : I×K),
          let y₀ : Y := ⟨w₀.2.val,LO w₀.2.property.1,w₀.2.property.2⟩
          let p₀ := P (c w₀).val
          y₀.val∈V₀→
          ∀ (new : Y→ℝ),τ (c w₀).val=new y₀→|new y₀-old y₀|≤ρ/3→
          ∀ (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
            (W : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T τ id D Past Fut E)
            (A : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T τ E Past Fut D e W)
            (O : Set (Quotient T)) (h : SpaceModel→ℝ),
            let ξ := (new y₀,e y₀.val)
            let a₀ := extChartAt STModel A.m
            IsOpen O→y₀.val∈O→O⊆W.O→W.O⊆e.source→ξ∈W.J×ˢA.Z→
            (∀ᶠ y in 𝓝 y₀,new y=h (e y.val)) →
            ∃ N R : Set M,IsOpen N∧p₀∈N∧IsOpen R∧R⊆N∩H.outside∧
              (∀ q∈N∩H.outside,q∈closure R→q∈R)∧
              (∀ᶠ w in 𝓝 w₀,(c w).val∈E→P (c w).val∈R)∧
              ∀ q∈R,∃ (v : G.U) (y : Y),p v=y.val∧y.val∈V₀∧v.val∈E∧
                |τ v.val-old y|<ρ∧P v.val=q∧
                ((∃ u : SpaceModel,(h u,u)∈A.F.source∧A.F (h u,u)=a₀ q) ↔ τ v.val=new y)

set_option maxHeartbeats 35000000 in
/-- The very same copied closed time band supplies an entire
genuine exterior room at a finite section event, not just its
central point. Read in the fixed physical inverse, the room is
relatively closed inside the original DOC locally: every such
limit lifts to the same compact buffer, hence lies in its E and
has the two strict height signs. Inbound genuine copied points
near the event lie in the same room, and the actual smooth
height reads the original first clock of each of those points. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actualS1_the_finite_copied_graph_has_one_real_open_DOC_room_with_exact_limits_and_its_own_smooth_zero_read
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C)  :
    ActualS1FiniteNativeWholeRoomConclusion B := by
  unfold ActualS1FiniteNativeWholeRoomConclusion
  classical
  intro G T p P E D τ Y old Past Fut L V₀ LC LO V₀o V₀L a ρ ρp ρa I K c cC cB cRead w₀ y₀ p₀ yV new centre small
    e W A O h ξ a₀ Oo yO OW We fit hnear
  let _ : T2Space (Quotient T) := G.baseT2
  let j (u : K) : Y := ⟨u.val,LO u.property.1,u.property.2⟩
  let time (w : I×K) : ℝ := τ (c w).val
  let base (w : I×K) : Quotient T := w.2.val
  have jC : Continuous j := continuous_subtype_val.subtype_mk _
  have bc : Continuous base := continuous_subtype_val.comp continuous_snd
  have pc : Continuous (fun w : I×K=>w.1.val) := continuous_subtype_val.comp continuous_fst
  have oC : Continuous old :=
    B.catalogue.data.actual_old_clock_reads_one_continuous_height_on_the_same_closed_visible_base
  have tc : Continuous time := by
    have same : time=(fun w : I×K=>old (j w.2)+w.1.val) := funext (fun w=>(cRead w).2)
    rw [same]
    exact (oC.comp (jC.comp continuous_snd)).add pc
  have ck (w : I×K) : p (c w)=base w := (cRead w).1
  let F := A.F
  let ea := e y₀.val
  let W0 := W.J×ˢA.Z
  have efit : ea∈e.target := A.ZE fit.2
  have yoz : y₀.val=e.symm ea := (e.left_inv (We (OW yO))).symm
  have ysmall : ∀ᶠ y in 𝓝 y₀,|old y-old y₀|<ρ/3 :=
    (oC.continuousAt.tendsto.eventually (ball_mem_nhds (old y₀) (show 0<ρ/3 by positivity))).mono
      (fun y Y=>by simpa only [Real.dist_eq] using (mem_ball.mp Y))
  obtain ⟨N₀,good₀,N₀o,yN₀⟩ := _root_.mem_nhds_iff.mp (ysmall.and hnear)
  have eC : ContinuousAt e.symm ea :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds efit)
  let A0 : Set (Quotient T) := O∩V₀
  have A0o : IsOpen A0 := Oo.inter V₀o
  have yA0 : y₀.val∈A0 := ⟨yO,yV⟩
  obtain ⟨N₁,N₁o,yN₁,N₁fit⟩ : ∃ N : Set (Quotient T),IsOpen N∧y₀.val∈N∧
      ∀ y : Y,y.val∈N→y∈N₀ := by
    obtain ⟨Q,QO,eq⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp N₀o
    use Q,QO
    exact ⟨(congrArg (fun Z : Set Y=> y₀∈Z) eq).mpr yN₀,
      fun y yQ=> (congrArg (fun Z : Set Y=>y∈Z) eq).mp yQ⟩
  have domainX : A.Z∩e.target∩e.symm ⁻¹' (A0∩N₁)∈𝓝 ea := by
    exact inter_mem (inter_mem (A.Zo.mem_nhds fit.2) (e.open_target.mem_nhds efit))
      (eC.tendsto ((A0o.inter N₁o).mem_nhds (yoz ▸ ⟨yA0,yN₁⟩)))
  obtain ⟨η,hη,inX⟩ := Metric.mem_nhds_iff.mp domainX
  let Zc := closedBall ea (η/2)
  let Zo := ball ea (η/2)
  have Xsub : Zc⊆A.Z∩e.target∩e.symm ⁻¹' (A0∩N₁) := fun _ Z=>inX
    ((closedBall_subset_ball (half_lt_self hη)) Z)
  have Xopen : Zo⊆Zc := ball_subset_closedBall
  let Cbase := e.symm '' Zc
  have baseComp : IsCompact Cbase :=
    (isCompact_closedBall ea (η/2)).image_of_continuousOn (e.continuousOn_symm.mono fun u U=>(Xsub U).1.2)
  have baseRegion : Cbase⊆A0∩N₁ := by rintro _ ⟨u,U,rfl⟩; exact (Xsub U).2
  let t₀ := new y₀
  obtain ⟨μ,hμ,Jmid⟩ := Metric.mem_nhds_iff.mp (W.Jo.mem_nhds fit.1)
  let ε := min (ρ/4) (μ/2)
  have εp : 0<ε := lt_min (by positivity) (half_pos hμ)
  let Tc := closedBall t₀ ε
  let To := ball t₀ ε
  have Tsub : Tc⊆W.J := fun _ T=> Jmid ((closedBall_subset_ball
    ((min_le_right (ρ/4) (μ/2)).trans_lt (half_lt_self hμ))) T)
  have Tin : To⊆Tc := ball_subset_closedBall
  have price (u : SpaceModel) (U : u∈Zc) (t : ℝ) (Tt : t∈Tc)
      (y : Y) (Eql : y.val=e.symm u) : |t-old y|<ρ := by
    have TY : |t-t₀|≤ε := by
      have V := mem_closedBall.mp (show t∈closedBall t₀ ε from Tt)
      simpa only [Real.dist_eq] using V
    have ZY : y∈N₀ := N₁fit _ (Eql.symm ▸ (Xsub U).2.2)
    have Q := (good₀ ZY).1
    have aε : ε≤ρ/4 := min_le_left _ _
    calc
      |t-old y| = |(t-t₀)+(t₀-old y₀)+(old y₀-old y)| := by congr 1; ring
      _ ≤ (|t-t₀|+|t₀-old y₀|)+|old y₀-old y| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ < ρ := by rw [abs_sub_comm (old y₀) (old y)]; linarith only [TY,aε,small,Q,ρp]
  have literal (w : I×K) (Y' : base w∈W.O) (T' : time w∈W.J) (U' : e (base w)∈A.Z) :
      P (c w).val∈a₀.source∧(time w,e (base w))∈F.source ∧
        F (time w,e (base w))=a₀ (P (c w).val) := by
    have native := A.native (time w,e (base w)) ⟨T',U'⟩
    have read := actualS1_the_exact_face_writer_recovers_the_true_short_class_and_written_clock
      G.U G.φ G.r G.T τ B.catalogue.data.τ_read D Past Fut E W (c w) (base w) (ck w) Y' T'
    have Q : W.f (time w) (e.symm (e (base w)))=(c w).val := by
      rw [e.left_inv (We Y')]
      exact read
    exact ⟨Q ▸ native.2.2.2.1,native.1,Q ▸ native.2.2.1⟩
  have time0 : time w₀=new y₀ := centre
  have tJ : time w₀∈W.J := by rw [time0]; exact fit.1
  have at0 := literal w₀ (OW yO) tJ fit.2
  have Xeq : (time w₀,e (base w₀))=ξ := Prod.ext time0 rfl
  have originF : F ξ=a₀ p₀ := (congrArg F Xeq).symm.trans at0.2.2
  have origS : p₀∈a₀.source := at0.1
  have ξS : ξ∈F.source := Xeq ▸ at0.2.1
  let q (u : M) : ℝ×SpaceModel := F.symm (a₀ u)
  have q0 : q p₀=ξ := by change F.symm (a₀ p₀)=ξ;rw [←originF,F.left_inv ξS]
  let src := a₀.source∩ a₀ ⁻¹' F.target
  have srcO : IsOpen src := (continuousOn_extChartAt A.m).isOpen_inter_preimage
    (isOpen_extChartAt_source A.m) F.open_target
  have pSrc : p₀∈src := by
    refine ⟨origS,?_⟩
    change a₀ p₀∈F.target
    rw [←originF]
    exact F.map_source ξS
  have qC : ContinuousOn q src :=
    F.continuousOn_symm.comp ((continuousOn_extChartAt A.m).mono inter_subset_left) inter_subset_right
  let N := src∩ q ⁻¹' (To×ˢZo)
  have No : IsOpen N := qC.isOpen_inter_preimage srcO (isOpen_ball.prod isOpen_ball)
  have pN : p₀∈N := ⟨pSrc,by change q p₀∈To×ˢZo; rw [q0]; exact ⟨mem_ball_self εp,mem_ball_self (half_pos hη)⟩⟩
  let R := N∩{u : M | A.lo (q u).2<(q u).1∧(q u).1<A.hi (q u).2}
  have noWrite : ∀ u∈N,q u∈W0 := fun u U=>⟨Tsub (Tin U.2.1),(Xsub (Xopen U.2.2)).1.1⟩
  have Ropen : IsOpen R := by
    have c : ContinuousOn q N := qC.mono inter_subset_left
    have lo := A.lo_smooth.continuousOn.comp c.snd (fun u U=>(noWrite u U).2)
    have hi := A.hi_smooth.continuousOn.comp c.snd (fun u U=>(noWrite u U).2)
    have L : IsOpen (N∩{u | A.lo (q u).2<(q u).1}) :=
      (lo.prodMk c.fst).isOpen_inter_preimage No (isOpen_lt continuous_fst continuous_snd)
    have H : IsOpen (N∩{u | (q u).1<A.hi (q u).2}) :=
      (c.fst.prodMk hi).isOpen_inter_preimage No (isOpen_lt continuous_fst continuous_snd)
    have E : R=(N∩{u | A.lo (q u).2<(q u).1})∩(N∩{u | (q u).1<A.hi (q u).2}) := by
      ext u
      simp only [R,mem_inter_iff,Set.mem_ofPred_eq]
      tauto
    rw [E]
    exact L.inter H
  let S := {w : I×K | base w∈Cbase ∧ time w∈Tc}
  have Scompact : IsCompact S := by
    let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (LC.inter_right isClosed_closure)
    exact ((baseComp.isClosed.preimage bc).inter (isClosed_closedBall.preimage tc)).isCompact
  let Kcopy : Set G.Q := (Subtype.val∘c) '' S
  have cpK : IsCompact Kcopy := Scompact.image (continuous_subtype_val.comp cC)
  have bufferK : Kcopy⊆B.buffer := by rintro _ ⟨u,_,rfl⟩; exact cB u
  have readX (w : I×K) (y : base w∈Cbase) : e (base w)∈Zc := by
    obtain ⟨u,U,eq⟩ := y
    rw [←eq,e.right_inv (Xsub U).1.2]
    exact U
  have readOpen (w : I×K) (y : base w∈Cbase) : base w∈W.O := OW (baseRegion y).1.1
  have nativeOpen (w : I×K) (Yw : base w∈Cbase) (Tw : time w∈Tc) :
      P (c w).val∈src ∧ q (P (c w).val)=(time w,e (base w)) := by
    have L := literal w (readOpen w Yw) (Tsub Tw) (Xsub (readX w Yw)).1.1
    refine ⟨⟨L.1,?_⟩,?_⟩
    · change a₀ (P (c w).val)∈F.target
      rw [←L.2.2]
      exact F.map_source L.2.1
    · change F.symm (a₀ (P (c w).val))=_
      rw [←L.2.2,F.left_inv L.2.1]
  have signs (w : I×K) (Yw : base w∈Cbase) (Tw : time w∈Tc) (Ew : (c w).val∈E) :
      A.lo (e (base w))<time w ∧ time w<A.hi (e (base w)) := by
    have D' : base w∈D := ⟨c w,Ew,ck w⟩
    have O' := readOpen w Yw
    have Rw := actualS1_the_exact_face_writer_recovers_the_true_short_class_and_written_clock
      G.U G.φ G.r G.T τ B.catalogue.data.τ_read D Past Fut E W (c w) (base w) (ck w) O' (Tsub Tw)
    have H := ((W.positive (base w) ⟨D',O'⟩).2.1 _ (Tsub Tw)).mpr (Rw.symm ▸ Ew)
    rwa [(A.ends _).1,(A.ends _).2] at H
  have room (u : M) (U : u∈R) :
      ∃ w : I×K, w∈S ∧ (c w).val∈E∧P (c w).val=u ∧
        |time w-old (j w.2)|<ρ ∧
        ((∃ v : SpaceModel,(h v,v)∈F.source∧F (h v,v)=a₀ u) ↔ time w=new (j w.2)) := by
    let v := (q u).2
    let t := (q u).1
    have Ux : v∈Zc := Xopen U.1.2.2
    have Ut : t∈Tc := Tin U.1.2.1
    have z := Xsub Ux
    have e' : e (e.symm v)=v := e.right_inv z.1.2
    have yV : e.symm v∈V₀ := z.2.1.2
    have hO : e.symm v∈W.O := OW z.2.1.1
    have yd : e.symm v∈D := (A.visible _ hO).1.mpr (by rw [e'];exact U.2.1.trans U.2.2)
    let k : K := ⟨e.symm v,V₀L yV,subset_closure yd⟩
    let y := j k
    have bound : |t-old y|<ρ := price v Ux t Ut y rfl
    let b : I := ⟨t-old y,abs_le.mp (bound.le.trans ρa)⟩
    let w : I×K := (b,k)
    have Tw : time w=t := by change τ (c w).val=t; rw [(cRead w).2]; change old y+(t-old y)=t; ring
    have Yw : base w∈Cbase := ⟨v,Ux,rfl⟩
    have ex : e (base w)=v := e'
    have wTc : time w∈Tc := by rw [Tw]; exact Ut
    have wR := nativeOpen w Yw wTc
    have qeq : q (P (c w).val)=q u := wR.2.trans (Prod.ext Tw ex)
    have Ep : P (c w).val=u := by
      have J := congrArg F qeq
      change F (F.symm (a₀ (P (c w).val)))=F (F.symm (a₀ u)) at J
      rw [F.right_inv wR.1.2,F.right_inv U.1.1.2] at J
      exact a₀.injOn wR.1.1 U.1.1.1 J
    have sameW : W.f (time w) (base w)=(c w).val :=
      actualS1_the_exact_face_writer_recovers_the_true_short_class_and_written_clock
        G.U G.φ G.r G.T τ B.catalogue.data.τ_read D Past Fut E W (c w) (base w) (ck w) hO (Tsub wTc)
    have E' : (c w).val∈E := by
      rw [←sameW]
      apply ((W.positive _ ⟨yd,hO⟩).2.1 _ (Tsub wTc)).mp
      rw [mem_Ioo,(A.ends _).1,(A.ends _).2,ex,Tw]
      exact U.2
    have hh : new y=h v := by
      have Hn := (good₀ (N₁fit y z.2.2)).2
      change new y=h (e (e.symm v)) at Hn
      rwa [e'] at Hn
    have cBound : |time w-old (j w.2)|<ρ := by rw [Tw]; exact bound
    refine ⟨w,⟨Yw,wTc⟩,E',Ep,cBound,?_⟩
    have Fread : F (q u)=a₀ u := F.right_inv U.1.1.2
    have Fsource : q u∈F.source := F.map_target U.1.1.2
    constructor
    · rintro ⟨v',src',eq'⟩
      have wEq : (h v',v')=q u := F.injOn src' Fsource (eq'.trans Fread.symm)
      have sp : v'=v := congrArg Prod.snd wEq
      have tm : h v'=t := congrArg Prod.fst wEq
      rw [sp] at tm
      exact Tw.trans (tm.symm.trans hh.symm)
    · intro Wm
      have sub : (h v,v)=q u := Prod.ext (hh.symm.trans (Wm.symm.trans Tw)) rfl
      exact ⟨v,sub.symm ▸ Fsource,(congrArg F sub).trans Fread⟩
  have RO : R⊆N∩H.outside := by
    intro u U
    obtain ⟨w,_,Ew,Eq,_,_⟩ := room u U
    exact ⟨U.1,Eq ▸ B.outside Ew⟩
  let RN : Set H.outside := (Subtype.val : H.outside→M) ⁻¹' R
  have closeR := B.actual_the_same_authentic_native_buffer_descends_the_open_DOC_and_keeps_its_own_compact_band_limits.2
    Kcopy cpK bufferK RN (fun u U=>by
      obtain ⟨w,W,Ew,Eq,_,_⟩ := room u.val U
      exact ⟨(c w).val,⟨⟨w,W,rfl⟩,Ew⟩,Eq⟩)
  have closedOriginal (u : M) (U : u∈N∩H.outside) (cl : u∈closure R) : u∈R := by
    let v : H.outside := ⟨u,U.2⟩
    have ci : v∈closure RN :=
      (actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
        Subtype.val H.actualOutside_isOpen.isOpenEmbedding_subtypeVal R v).mp cl
    obtain ⟨_,⟨⟨w,W,rfl⟩,Ew⟩,Pu⟩ := closeR v ci
    have pu : P (c w).val=u := Pu
    have qeq : q u=(time w,e (base w)) := (congrArg q pu).symm.trans (nativeOpen w W.1 W.2).2
    refine ⟨U.1,?_⟩
    change A.lo (q u).2<(q u).1∧(q u).1<A.hi (q u).2
    rw [qeq]
    exact signs w W.1 W.2 Ew
  have near (w : I×K) : ((time w,e (base w))∈To×ˢZo ∧ base w∈e.source)→(c w).val∈E→P (c w).val∈R := by
    rintro ⟨wN,wS⟩ WE
    have Yw : base w∈Cbase := ⟨e (base w),Xopen wN.2,e.left_inv wS⟩
    have native := nativeOpen w Yw (Tin wN.1)
    refine ⟨⟨native.1,?_⟩,?_⟩
    · change q (P (c w).val)∈To×ˢZo
      rw [native.2]
      exact wN
    · change A.lo (q (P (c w).val)).2<(q (P (c w).val)).1∧
        (q (P (c w).val)).1<A.hi (q (P (c w).val)).2
      rw [native.2]
      exact signs w Yw (Tin wN.1) WE
  have localRead : ∀ᶠ w in 𝓝 w₀,(time w,e (base w))∈To×ˢZo ∧ base w∈e.source := by
    have Src : base w₀∈e.source := We (OW yO)
    have Cb : ContinuousAt base w₀ := bc.continuousAt
    have E0 : ContinuousAt e (base w₀) := e.continuousOn.continuousAt (e.open_source.mem_nhds Src)
    have Ce : ContinuousAt (fun w=>e (base w)) w₀ := ContinuousAt.comp (f:=base) E0 Cb
    have H : To×ˢZo∈𝓝 (time w₀,e (base w₀)) := by
      rw [show time w₀=t₀ from centre]
      exact (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self εp,mem_ball_self (half_pos hη)⟩
    exact ((tc.continuousAt.prodMk Ce).tendsto.eventually H).and
      (Cb.tendsto.eventually (e.open_source.mem_nhds Src))
  refine ⟨N,R,No,pN,Ropen,RO,closedOriginal,localRead.mono near,?_⟩
  intro u U
  obtain ⟨w,W,Ew,Pu,pay,formula⟩ := room u U
  exact ⟨c w,j w.2,ck w,(baseRegion W.1).1.2,Ew,pay,Pu,formula⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actualS1_the_finite_copied_graph_has_one_real_open_DOC_room_with_exact_limits_and_its_own_smooth_zero_read
