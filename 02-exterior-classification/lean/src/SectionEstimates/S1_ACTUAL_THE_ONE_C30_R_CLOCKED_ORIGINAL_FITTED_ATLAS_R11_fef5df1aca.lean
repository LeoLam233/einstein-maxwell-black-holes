import TOD4_TOD5_S1_ACTUAL_THE_TRUE_GAMMA_COLLAR_ROOMS_REGISTER_THEIR_SAMPLES_AND_THEIR_RECEIVING_SUPPORTS_ON_ONE_SPATIAL_DOMAIN_R3
import TOD4_TOD5_S1_ACTUAL_THE_FIXED_OLD_SHELF_AND_ONE_CUTOFF_DETERMINE_ONE_FINITE_PARTITION_OF_GENUINE_EXACT_AND_INWARD_ROOMS_R2
import TOD4_TOD5_S1_ACTUAL_ONE_SMOOTHING_FAMILY_USES_EXACT_OLD_DONORS_ON_ITS_FIXED_SHELF_AND_INWARD_DONORS_EVERYWHERE_ELSE_R2
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_NATIVE_DONORS_AND_THEIR_ACTUAL_FITTED_RECEIVING_CHARTS_GLUE_ONE_STRICT_PHYSICAL_HEIGHT_R4
import TOD4_TOD5_S1_ACTUAL_ONE_SMOOTH_CUTOFF_AND_ONE_ACCURACY_KEEP_THE_TRUE_SIGNED_RIMS_AND_OLD_ANNULAR_GERMS_R2
import TOD4_TOD5_S1_ACTUAL_THE_SAME_SMOOTH_NATIVE_SECTION_EXTENDS_ITS_HEIGHT_ONLY_ON_THE_TRUE_CLOSED_VISIBLE_BASE_R2

namespace EMClassification
open Set Filter Function Topology Metric MeasureTheory Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
  {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}

namespace ActualS1RawCatalogueWithOriginalOpenLabelBuffer

/-- A physical output of actual smoothing, retaining the literal
first clock and its signed side at the fixed native coordinates.
This is the consumer-facing input to the return-to-the-DOC argument. -/
def S1FittedHeightGermWithOpenSmoothReceiver (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C)
    (height : B.s1Y→ℝ) (y : B.s1Y) : Prop :=
  ∃ (e : OpenPartialHomeomorph B.s1q SpaceModel)
    (W : B.S1WeakWriter) (A : B.S1PhysicalWriter e W)
    (O : Set B.s1q) (h : SpaceModel→ℝ),
    let q := (height y,e y.val)
    let g := actualS1NativeProductMetric (coordTensor H.g A.m) A.F
    IsOpen O∧y.val∈O∧O⊆W.O∧W.O⊆e.source∧q∈W.J×ˢA.Z∧
    (∀ w∈W.J×ˢA.Z,ContDiffAt ℝ ∞ A.F.symm (A.F w))∧
    (∃ D : Set SpaceModel,IsOpen D∧q.2∈D∧ContDiffOn ℝ ∞ h D)∧h q.2=height y∧
    (∀ᶠ y' in 𝓝 y,height y'=h (e y'.val))∧
    ∃ m>0,∀ v : ActualS1NativeProductModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→
      m≤v.1-fderiv ℝ h q.2 v.2

/-- The input clocks, end annulus and signed rims of the single
actual closed visible base, with its fitted smooth-height conclusion. -/
def ActualS1ClockedOriginalGammaSmoothHeightWithOpenReceiversContract
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) : Prop :=
    let G := B.catalogue.data.core
    ∀ (K L : Set B.s1q),IsCompact K→IsCompact L→L⊆interior K→K⊆interior G.W→
      (L∩B.s1Y).Nonempty →
      (∀ q : B.s1Y,q.val∈K→(G.Γ q).val∈B.buffer) →
    ∀ (A Rp Rf : Set B.s1Y),IsCompact A→IsCompact Rp→IsCompact Rf→
      (∀ y∈A,y.val∈L∧B.s1physical (G.Γ y).val∈H.outside)→
      (∀ y∈Rp,y.val∈L∧B.s1physical (G.Γ y).val∉H.outside)→
      (∀ y∈Rf,y.val∈L∧B.s1physical (G.Γ y).val∉H.outside)→
    ∀ {ι : Type*} (J : Finset ι) (C₂ : ι→OpenPartialHomeomorph G.Q M) (m : ι→M)
      (U : ι→Set G.Q) (τ₂ : G.Q→ℝ),
    (∀ j∈J,IsOpen (U j)∧U j⊆(C₂ j).source∧
      MapsTo B.s1physical (closure (U j)) (extChartAt STModel (m j)).source∧
      EqOn B.s1physical (C₂ j) (C₂ j).source) →
    (∀ j∈J,ContMDiffOn STModel RModel ∞ (τ₂∘(C₂ j).symm) ((C₂ j) '' U j)) →
    (∀ j∈J,∀ y∈U j,∀ v : SpaceTimeModel,
      let ep := extChartAt STModel (m j)
      let z := ep (G.π y.val)
      let g := H.actualS1AuxiliaryWrittenMetric G.V (m j)
      let g₁ := coordTensor H.g (m j)
      chartB g z v v=1→chartB g₁ z v v≤0→
        chartB g₁ z v (writtenTime G.V (m j) z)≤0→
        (1/2:ℝ)≤fderiv ℝ (τ₂∘(C₂ j).symm∘ep.symm) z v) →
    (∀ q : B.s1Y,q.val∈K→(G.Γ q).val∈⋃ j∈J,U j) →
    ContinuousOn (B.s1clock τ₂) ((Subtype.val : B.s1Y→B.s1q) ⁻¹' K) →
    (∀ y∈Rp,B.s1clock τ₂ y<0)→(∀ y∈Rf,0<B.s1clock τ₂ y)→
    ∀ ρ>0,∃ height : B.s1Y→ℝ,Continuous height∧
      (∀ y : B.s1Y,y.val∈L→|height y-B.s1old y|≤ρ/3)∧
      (∀ y∈Rp,B.s1old y<height y)∧(∀ y∈Rf,height y<B.s1old y)∧
      (∀ y∈A,height=ᶠ[𝓝 y]B.s1old)∧
      ∀ y : B.s1Y,y.val∈L→B.S1FittedHeightGermWithOpenSmoothReceiver height y

set_option maxHeartbeats 65000000 in
/-- Smooth the *one actual clocked Gamma* across its artificial
frontier. Every donor and receiver is selected in the actual local
physical atlas, with samples restricted to the original open gap.
A common cutoff, sinh scale, and value accuracy give the two strict
signed rims and the whole unchanged annular germ. A single smooth
blend is extended only to the original closed visible base. -/
theorem actual_its_same_original_clocked_gamma_has_one_smooth_height_with_strict_open_smooth_receivers_and_both_artificial_rim_signs
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    B.ActualS1ClockedOriginalGammaSmoothHeightWithOpenReceiversContract := by
  unfold ActualS1ClockedOriginalGammaSmoothHeightWithOpenReceiversContract
  classical
  intro G K L KC LC LK KG nonempty buffer A Rp Rf AC RpC RfC oldA pR fR ι J C₂ m U τ₂ charts clockSmooth price
    realClock CClock pneg fpos ρ ρ₀
  let Q := B.s1q
  let _ : T2Space Q := G.baseT2
  let 𝒴 := B.s1Y
  let IX : Set G.Q := Subtype.val ⁻¹' (G.f '' (Subtype.val ⁻¹' C))
  obtain ⟨e,trans,rooms⟩ := B.catalogue.atlas
  let O : Set Q := ⋃ i : IX,(e i).source
  have allO (y : 𝒴) : y.val∈O := by
    obtain ⟨i,_,V,_,Y,VW,WE,_,_⟩ := rooms y
    exact mem_iUnion.mpr ⟨i,WE (VW Y)⟩
  have sON : O.Nonempty := by
    obtain ⟨z,Z⟩ := nonempty
    exact ⟨z,allO ⟨z,Z.2⟩⟩
  obtain ⟨er,Oo,OSC,write,OCt,OM,OL,At⟩ :=
    actualS1_the_true_open_short_span_has_a_smooth_manifold_structure_with_exactly_its_original_physical_atlas
      _ G.quo e O rfl sON trans
  let _ : SecondCountableTopology O := OSC
  let _ : ChartedSpace SpaceModel O := OCt
  let _ : IsManifold CutModel ∞ O := OM
  let jy (q : 𝒴) : O := ⟨q.val,allO q⟩
  have jyC : Continuous jy := continuous_subtype_val.subtype_mk _
  let L₀ : Set 𝒴 := Subtype.val ⁻¹' L
  let K₀ : Set 𝒴 := Subtype.val ⁻¹' K
  have visClosed : IsClosed 𝒴 := G.Wc.isClosed.inter isClosed_closure
  have visCompact (L : Set Q) (LC : IsCompact L) :
      IsCompact ((Subtype.val : 𝒴→Q) ⁻¹' L) := by
    have Eq : (Subtype.val : 𝒴→Q) '' ((Subtype.val : 𝒴→Q) ⁻¹' L)=L∩𝒴 := by
      ext z
      constructor
      · rintro ⟨y,Y,rfl⟩
        exact ⟨Y,y.property⟩
      · intro Z
        exact ⟨⟨z,Z.2⟩,Z.1,rfl⟩
    exact Subtype.isCompact_iff.mpr (Eq.symm ▸ LC.inter_right visClosed)
  have L₀C : IsCompact L₀ := visCompact L LC
  have K₀C : IsCompact K₀ := visCompact K KC
  let L' := jy '' L₀
  let A' := jy '' A
  let P' := jy '' Rp
  let F' := jy '' Rf
  let phys (y : 𝒴) := B.s1physical (G.Γ y).val
  have phC : Continuous phys := B.physical.comp (continuous_subtype_val.comp G.ΓE.continuous)
  let B₀ := K₀∩phys ⁻¹' H.outsideᶜ
  let B' := jy '' B₀
  have L'C : IsCompact L' := L₀C.image jyC
  have A'C : IsCompact A' := AC.image jyC
  have B'C : IsCompact B' := (K₀C.inter_right (H.actualOutside_isOpen.isClosed_compl.preimage phC)).image jyC
  have P'C : IsCompact P' := RpC.image jyC
  have F'C : IsCompact F' := RfC.image jyC
  have jI : Injective jy := fun a b E=>Subtype.ext (congrArg (fun u : O=>u.val) E)
  have A'L : A'⊆L' := by rintro _ ⟨y,Y,rfl⟩; exact ⟨y,(oldA y Y).1,rfl⟩
  have P'B : P'⊆B' := by
    rintro _ ⟨y,Y,rfl⟩
    exact ⟨y,⟨(show y.val∈K from interior_subset (LK (pR y Y).1)),(pR y Y).2⟩,rfl⟩
  have F'B : F'⊆B' := by
    rintro _ ⟨y,Y,rfl⟩
    exact ⟨y,⟨(show y.val∈K from interior_subset (LK (fR y Y).1)),(fR y Y).2⟩,rfl⟩
  have BA : Disjoint B' A' := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y,Y,rfl⟩ ⟨z,Z,E⟩
    exact Y.2 ((jI E) ▸ (oldA z Z).2)
  have oldDOC (y : 𝒴) (Y : y.val∈K) (Yp : phys y∈H.outside) : y.val∈B.s1D := by
    obtain ⟨i,W,N,_,yN,NW,WE,⟨R,_⟩,agree⟩ := rooms y
    have yW := NW yN
    have yE := WE yW
    obtain ⟨z,Z,Eq⟩ : y.val∈(e i).symm '' R.Z := R.Oread ▸ yW
    have Q : e i y.val=z := by rw [←Eq,(e i).right_inv (R.ZE Z)]
    have gap : R.lo (e i y.val)≤R.hi (e i y.val) := (R.visible _ yW).2.mp y.property.2
    have cl := R.actual_same_closed_height_is_in_the_closure_of_its_unchanged_copied_exterior
      (e i y.val) (Q.symm ▸ Z) gap
    rw [(e i).left_inv yE,←agree y yN] at cl
    have EG := B.exact_in_buffer (G.Γ y).val ⟨buffer y Y,cl⟩ Yp
    exact ⟨G.Γ y,EG,G.Γp y⟩
  obtain ⟨ON,ONo,ONr⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp
    (H.actualOutside_isOpen.preimage phC)
  have remembers (y : 𝒴) : y.val∈ON↔phys y∈H.outside := by
    exact Iff.of_eq (congrArg (fun Z : Set 𝒴=>y∈Z) ONr)
  let V : Set O := Subtype.val ⁻¹' (ON∩B.s1D)
  have Do : IsOpen B.s1D :=
    G.quo.isOpenMap _ ((G.D₀_open.preimage continuous_subtype_val).preimage continuous_subtype_val)
  have Vo : IsOpen V := (ONo.inter Do).preimage continuous_subtype_val
  have AV : A'⊆V := by
    rintro _ ⟨y,Y,rfl⟩
    exact ⟨(remembers y).mpr (oldA y Y).2,
      oldDOC y (interior_subset (LK (oldA y Y).1)) (oldA y Y).2⟩
  let Window : Set O := Subtype.val ⁻¹' interior K
  have WO : IsOpen Window := isOpen_interior.preimage continuous_subtype_val
  have LW : L'⊆Window := by rintro _ ⟨y,Y,rfl⟩; exact LK Y
  let q (l : L') : 𝒴 := ⟨l.val.val,by
    obtain ⟨y,Y,E⟩ := l.property
    exact (congrArg Subtype.val E) ▸ y.property⟩
  let Paid (k : L') (P W : Set O) : Prop :=
    ∃ (i : IX) (Z : Set Q) (A : S1GammaSmoothingCell B τ₂ (q k) Z (e i)),
      Z⊆interior K∧Z⊆(Subtype.val : O→Q) '' P∧W=(Subtype.val : O→Q) ⁻¹' A.O
  have givenRoom (l : L') (P : Set O) (Po : IsOpen P) (pP : l.val∈P) :
      ∃ W : Set O,IsOpen W∧l.val∈W∧W⊆P∧Paid l P W := by
    let Z := interior K∩(Subtype.val : O→Q) '' P
    have Zo : IsOpen Z := isOpen_interior.inter (Oo.isOpenMap_subtype_val P Po)
    have Zq : (q l).val∈Z := ⟨LW l.property,⟨l.val,pP,rfl⟩⟩
    have cK : (q l).val∈K := interior_subset Zq.1
    obtain ⟨i,⟨A⟩⟩ :=
      B.actual_one_genuine_selected_clock_pays_a_registered_smoothing_cell_in_every_requested_open_original_collar
        e rooms J C₂ m U τ₂ charts clockSmooth price Z Zo (inter_subset_left.trans (interior_subset.trans KG))
        (q l) Zq (buffer (q l) cK) (realClock (q l) cK)
    let W := (Subtype.val : O→Q) ⁻¹' A.O
    refine ⟨W,A.Oo.preimage continuous_subtype_val,A.qO,?_,
      i,Z,A,inter_subset_left,inter_subset_right,rfl⟩
    intro z Z'
    obtain ⟨w,W,E⟩ := (A.OV Z').2
    exact (Subtype.ext E : w=z) ▸ W
  obtain ⟨χ,One,Zero,χS,_,χbound,OneO,badOne,one,ZeroO,_,ZeroV,zero,
    Shelf,_,Aint,shZero,F,N,θ,U₀,No,LN,NC,weights,refined,onlyExact,Akeep⟩ :=
    actualS1_one_true_compact_gamma_shelf_and_one_cutoff_produce_one_exact_or_inward_supported_partition
      L' A' B' V Window L'C A'C B'C A'L BA Vo AV WO LW Paid givenRoom
  let I := ↥F
  let θ' (i : I) := θ i.val
  have pres (i : I) := refined i.val i.property
  choose ind Z cell cellK cellP cellU using (fun i : I=>(pres i).2.2.2.1)
  let ea (i : I) := e (ind i)
  let ra (i : I) := er (ind i)
  let W (i : I) := (cell i).W
  let R (i : I) := (cell i).R
  let Y (i : I) := (cell i).Y
  let Yplus (i : I) := (cell i).Yplus
  let Kt (i : I) := (cell i).target
  let Samp (i : I) := (cell i).sample
  let Kp (i : I) := (cell i).K
  let u (i : I) := (cell i).u
  let w (i : I) := (cell i).w
  let g (i : I) := (cell i).g
  let Exact (i : I) : Prop := i.val.val∈Shelf
  let χ' (i : I) := χ∘(ra i).symm
  let Inner (i : I) := (ra i).target∩(ra i).symm ⁻¹' One
  have raSrc (i : I) : (ra i).source=(Subtype.val : O→Q) ⁻¹' (ea i).source := (write (ind i)).1
  have raRead (i : I) (z : O) : ra i z=ea i z.val := (write (ind i)).2 z
  have raAtlas (i : I) : ra i∈atlas SpaceModel O := by
    have incl : er (ind i)∈range er := mem_range_self (ind i)
    exact (congrArg (fun Z : Set (OpenPartialHomeomorph O SpaceModel)=>er (ind i)∈Z) At.symm) ▸ incl
  have eaO (i : I) : (ea i).source⊆O := fun z Z=>mem_iUnion.mpr ⟨ind i,Z⟩
  have raInv (i : I) (z : SpaceModel) (Z : z∈(ea i).target) :
      z∈(ra i).target∧((ra i).symm z).val=(ea i).symm z := by
    let l : O := ⟨(ea i).symm z,eaO i ((ea i).map_target Z)⟩
    have S : l∈(ra i).source := by rw [raSrc i]; exact (ea i).map_target Z
    have R : ra i l=z := (raRead i l).trans ((ea i).right_inv Z)
    have er : (ra i).symm z=l := by rw [←R,(ra i).left_inv S]
    exact ⟨R ▸ (ra i).map_source S,congrArg Subtype.val er⟩
  have qClocks (i : I) (z : SpaceModel) (X : z∈Y i) :
      ∃ y : 𝒴, jy y=(ra i).symm z∧y.val∈K∧
        (jy y)∈Window∩(if i.val.val∈Shelf then Zero else Shelfᶜ)∧
        G.Γ y=(W i).γ ((ea i).symm z)∧u i z=B.s1old y∧w i (u i z,z)=B.s1clock τ₂ y := by
    obtain ⟨y,yy,Z,same,uo,wo⟩ := (cell i).samples.2.1 z X
    have tz := ((cell i).R.ZE X.2.1)
    have id : jy y=(ra i).symm z := Subtype.ext (yy.trans (raInv i z tz).2.symm)
    obtain ⟨y',Y',Eq⟩ := cellP i Z
    have E' : y'=jy y := Subtype.ext Eq
    have ge : G.Γ y=(W i).γ ((ea i).symm z) := by rw [←yy]; exact same
    exact ⟨y,id,interior_subset (cellK i Z),E' ▸ Y',ge,uo,wo⟩

  have inRoom (i : I) (y : O) (P : y∈tsupport (θ' i)) : y.val∈(cell i).O := by
    change y∈(Subtype.val : O→Q) ⁻¹' (cell i).O
    rw [←cellU i]
    exact (pres i).2.2.2.2.1 P
  have targ (i : I) (y : O) (P : y∈tsupport (θ' i)) (Y : y.val∈𝒴) :
      ea i y.val∈Kt i :=
    ((cell i).read_active_visible_target).2.2 y.val ⟨inRoom i y P,Y.2⟩
  have exactT (i : I) (P : Exact i) (z : SpaceModel) (Z : z∈Kt i) : χ' i z=0 := by
    obtain ⟨y,E,_,Q,_,_,_⟩ := qClocks i z ((cell i).target_in_domain Z)
    have flat : jy y∈(if Exact i then Zero else Shelfᶜ) := Q.2
    have Z0 : jy y∈Zero := by simpa only [ite_eq_left P] using flat
    change χ ((ra i).symm z)=0
    rw [←E]
    exact zero _ Z0
  have Ropen (i : I) : IsOpen (Inner i) :=
    (ra i).continuousOn_symm.isOpen_inter_preimage (ra i).open_target OneO
  have rOne (i : I) (z : SpaceModel) (Z : z∈Inner i) : χ' i z=1 := one _ Z.2
  have χDiff (i : I) (z : ActualS1NativeProductModel) (Z : z∈Kp i) : ContDiffAt ℝ ∞ (χ' i) z.2 := by
    have zt := (raInv i z.2 ((cell i).R.ZE ((cell i).matrixRoom Z).2)).1
    have FF := contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) (raAtlas i))
    have CC : ContMDiffOn CutModel RModel ∞ (χ' i) (ra i).target :=
      χS.comp_contMDiffOn FF
    exact ((contMDiffOn_iff_contDiffOn.mp CC).contDiffAt ((ra i).open_target.mem_nhds zt))
  let Test (i : I) := (closure (Samp i)\Inner i) ∪ (if Exact i then Kt i else ∅)
  let NativePrice (i : I) := Classical.choice (cell i).samples.1
  have testData (i : I) : IsCompact (Test i)∧Test i⊆Y i := by
    have Cc : IsCompact (closure (Samp i)) := by
      have Q : closure (Samp i)⊆closedBall (ea i (q i.val).val) (cell i).s :=
        closure_minimal (fun z Z=>ball_subset_closedBall Z.1) isClosed_closedBall
      exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Q
    have D' : IsCompact (closure (Samp i)\Inner i) := Cc.inter_right (Ropen i).isClosed_compl
    have testFit : closure (Samp i)\Inner i⊆Y i := fun z Z=>(cell i).samples.2.2.2.2.2.1 Z.1
    by_cases P : Exact i
    · simpa only [Test,ite_eq_left P] using
        And.intro (D'.union (cell i).samples.2.2.2.1) (union_subset testFit (cell i).target_in_domain)
    · simpa only [Test,ite_eq_right P,union_empty] using And.intro D' testFit
  have oldDev (i : I) (z : SpaceModel) (Z : z∈Test i) :
      z∈(R i).Z∧(R i).lo z≤(R i).hi z∧
      ((W i).γ ((ea i).symm z)).val∈B.buffer∧B.s1physical ((W i).γ ((ea i).symm z)).val∈H.outside := by
    have Zu := (testData i).2 Z
    obtain ⟨y,Gy,Yk,In,Eq,_,_⟩ := qClocks i z Zu
    have old : phys y∈H.outside := by
      rcases Z with trans|which
      · by_contra H'
        have bad : jy y∈B' := ⟨y,⟨Yk,H'⟩,rfl⟩
        have az : z∈(ra i).target := (raInv i z ((R i).ZE Zu.2.1)).1
        have xO : (ra i).symm z∈One := by rw [←Gy]; exact badOne bad
        exact trans.2 ⟨az,xO⟩
      · by_cases E : Exact i
        · have Iz : jy y∈(if Exact i then Zero else Shelfᶜ) := In.2
          have ZZ : jy y∈Zero := by simpa only [ite_eq_left E] using Iz
          exact (remembers y).mp (ZeroV ZZ).1
        · have Iz : z∈(if Exact i then Kt i else ∅) := which
          have h : z∈(∅ : Set SpaceModel) := by simpa only [ite_eq_right E] using Iz
          exact h.elim
    exact ⟨Zu.2.1,Zu.2.2,by rw [←Eq]; exact buffer y Yk,by rw [←Eq]; exact old⟩
  have nm (i : I) :=
    Tod4.ActualS1WrittenPhysicalWeakRoom.actual_the_transition_and_exact_annular_cells_pay_the_true_old_native_conormal_from_their_own_visible_DOC_points
      (R i) B.buffer B.exact_in_buffer rfl (Test i) (Y i) (Yplus i) (Kp i) (w i)
      (testData i).1 (testData i).2 (oldDev i) (NativePrice i)
  choose mr mr₀ mrPay using (fun i=>(nm i).2)
  obtain ⟨mold,mold₀,_,_,lower⟩ :=
    actualS1_finitely_many_actual_deformation_rooms_pay_one_positive_lower_and_one_finite_upper_price
      (Finset.univ : Finset I) mr mr mr (fun _=>0) (fun _=>0) (fun _=>0)
      (fun i _=>mr₀ i) (fun i _=>mr₀ i) (fun i _=>mr₀ i)
  have testMem (i : I) (z : SpaceModel)
      (Z : z∈closure (Samp i)\Inner i∨(Exact i∧z∈Kt i)) : z∈Test i := by
    rcases Z with L|⟨E,Z⟩
    · exact Or.inl L
    · have Z' : z∈(if Exact i then Kt i else ∅) := by simpa only [ite_eq_left E] using Z
      exact Or.inr Z'
  have allowed (i : I) (z : SpaceModel) (Z : z∈Y i) : χ' i z∈Icc (0:ℝ) 1 := χbound _
  have smallFit (i : I) := (cell i).samples.2.2.2.2.2.2.2
  obtain ⟨a,a₀,eps,ep,solver⟩ :=
    actualS1_the_same_finite_true_cutoff_offers_both_exact_old_shelf_donors_and_inward_smooth_donors_with_one_real_price
      Y Samp Yplus Inner Kt (fun i=>(cell i).samples.2.2.1) Ropen
      (fun i=>(isCompact_closedBall (ea i (q i.val).val) (cell i).s).of_isClosed_subset
        isClosed_closure (closure_minimal (fun z Z=>ball_subset_closedBall Z.1) isClosed_closedBall))
      (fun i=>(cell i).samples.2.2.2.2.2.2.1)
      (fun i=>(cell i).samples.2.2.2.2.2.1)
      (fun i=>(cell i).samples.2.2.2.2.1)
      Kp (fun _=>isCompact_closedBall _ _) (fun _=>convex_closedBall _ _) u χ' w g NativePrice
      χDiff (fun i=>(cell i).clockSmooth) allowed rOne Exact exactT
      (fun i z Z=>(nm i).1 z (testMem i z Z)) mold mold₀
      (fun i z Z v X G=>(mul_le_mul_of_nonneg_right (lower i (Finset.mem_univ i)).1 (norm_nonneg _)).trans
        (mrPay i z (testMem i z Z) v X G))
      (fun i=>(cell i).dir) (fun i=>(cell i).ε) (fun i=>(cell i).eps) smallFit
  let magnitude (y : 𝒴) := |Real.sinh (a*B.s1clock τ₂ y)|
  have MC : ContinuousOn magnitude K₀ :=
    (Real.continuous_sinh.comp_continuousOn (continuousOn_const.mul CClock)).abs
  obtain ⟨b,bound⟩ := (K₀C.image_of_continuousOn MC).bddAbove
  let b₀ := max 1 b
  have Bp : 0<b₀ := zero_lt_one.trans_le (le_max_left _ _)
  let ε := min (eps/2) (ρ/(12*b₀))
  have εp : 0<ε := lt_min (half_pos ep) (div_pos ρ₀ (by positivity))
  have εeps : ε∈Ioo (0:ℝ) eps := ⟨εp,(min_le_left _ _).trans_lt (half_lt_self ep)⟩
  let movedY (y : 𝒴) := B.s1old y-ε*(χ (jy y)*Real.sinh (a*B.s1clock τ₂ y))
  let movedO (y : O) : ℝ := if Y : y.val∈𝒴 then movedY ⟨y.val,Y⟩ else 0
  let movedQ (y : Q) : ℝ := if OY : y∈O then movedO ⟨y,OY⟩ else 0
  let movedNative (i : I) (z : SpaceModel) := u i z-ε*(χ' i z*Real.sinh (a*w i (u i z,z)))
  have Mread (y : 𝒴) : movedO (jy y)=movedY y := dite_eq_left y.property
  have Mqread (y : O) : movedQ y.val=movedO y := dite_eq_left y.property
  have mdRead (i : I) (z : SpaceModel) (Z : z∈Y i) :
      movedNative i z=movedQ ((ea i).symm z) := by
    obtain ⟨y,Yeq,_,_,_,old,new⟩ := qClocks i z Z
    have Zy : y.val=(ea i).symm z := (congrArg Subtype.val Yeq).trans (raInv i z ((R i).ZE Z.2.1)).2
    change u i z-ε*(χ ((ra i).symm z)*Real.sinh (a*w i (u i z,z)))=_
    rw [←Zy,←Yeq,new,old,show movedQ y.val=movedO (jy y) from Mqread (jy y),Mread]
  obtain ⟨μ,μp,band,donors⟩ := solver ε εeps
  have drift (y : 𝒴) (Y : y∈L₀) : |movedY y-B.s1old y|≤ρ/6 := by
    have yK : y∈K₀ := by change y.val∈K; exact interior_subset (LK Y)
    have V : magnitude y≤b₀ := (bound ⟨y,yK,rfl⟩).trans (le_max_right (1:ℝ) b)
    have hb : ε*b₀≤ρ/12 := by
      have t := (le_div_iff₀ (show 0<12*b₀ by positivity)).mp (min_le_right (eps/2) (ρ/(12*b₀)))
      have eq : ε*(12*b₀)=12*(ε*b₀) := by ring
      rw [eq] at t
      linarith only [t]
    calc
      |movedY y-B.s1old y|≤|ε*Real.sinh (a*B.s1clock τ₂ y)| :=
        actualS1_the_true_base_cutoff_does_not_increase_the_signed_sinh_vertical_displacement
          (B.s1old y) (B.s1clock τ₂ y) (χ (jy y)) a ε (χbound _).1 (χbound _).2
      _=ε*magnitude y := by simp only [abs_mul,abs_of_pos εp,magnitude]
      _≤ε*b₀ := mul_le_mul_of_nonneg_left V εp.le
      _≤ρ/6 := by linarith only [hb,ρ₀]
  have rpL : Rp⊆L₀ := fun y Y=>(pR y Y).1
  have rfL : Rf⊆L₀ := fun y Y=>(fR y Y).1
  have rpK : Rp⊆K₀ := rpL.trans (fun y Y=>show y.val∈K from interior_subset (LK Y))
  have rfK : Rf⊆K₀ := rfL.trans (fun y Y=>show y.val∈K from interior_subset (LK Y))
  have rone (y : 𝒴) (Y : y∈Rp∪Rf) : χ (jy y)=1 := one _ (badOne
    (Y.elim (fun R=>P'B ⟨y,R,rfl⟩) (fun R=>F'B ⟨y,R,rfl⟩)))
  obtain ⟨d,dp,signs⟩ :=
    actualS1_one_native_blend_height_tolerance_keeps_the_real_compact_rims_and_original_time_frontier
      L₀ Rp Rf RpC RfC rpL rfL B.s1old (B.s1clock τ₂) (χ∘jy) B.s1old B.s1old
      (CClock.mono rpK) (CClock.mono rfK) pneg fpos (fun _ _=>rfl) (fun _ _=>rfl) rone
      ρ a ε ρ₀ a₀ εp drift
  let Receiver (i : I) := ea i '' ((Subtype.val : O→Q) '' (L'∩tsupport (θ' i)))
  have RecC (i : I) : IsCompact (Receiver i) := by
    have Sc : IsClosed (tsupport (θ' i)) := isClosed_tsupport (θ' i)
    have compact : IsCompact ((Subtype.val : O→Q) '' (L'∩tsupport (θ' i))) :=
      (L'C.inter_right Sc).image continuous_subtype_val
    have valid : (Subtype.val : O→Q) '' (L'∩tsupport (θ' i))⊆(ea i).source := by
      rintro _ ⟨y,Y,rfl⟩
      exact (cell i).OE (inRoom i y Y.2)
    exact compact.image_of_continuousOn ((ea i).continuousOn.mono valid)
  have eR (i : I) : Receiver i⊆Kt i := by
    rintro _ ⟨_,⟨z,⟨⟨y,Y,E⟩,A⟩,rfl⟩,rfl⟩
    exact targ i z A (by rw [←E]; exact y.property)
  have reCN (i : I) : MapsTo (ra i).symm (Receiver i) N := by
    rintro _ ⟨_,⟨z,⟨Z,A⟩,rfl⟩,rfl⟩
    have ez : z∈(ra i).source := by rw [raSrc i]; exact (cell i).OE (inRoom i z A)
    rw [←raRead i z,(ra i).left_inv ez]
    exact LN Z
  have supportSrc (i : I) : (Subtype.val : O→Q) '' tsupport (θ' i)⊆(ea i).source := by
    rintro _ ⟨z,Z,rfl⟩
    exact (cell i).OE (inRoom i z Z)
  have supportFit (i j : I) :
      ((Subtype.val : O→Q) '' tsupport (θ' i))∩((ea j).symm '' Receiver j)⊆(ea i).symm '' Kt i := by
    rintro z ⟨⟨y,Hy,Ey⟩,⟨w,⟨_,⟨v,⟨⟨k,Kk,Eq⟩,Jw⟩,rfl⟩,W⟩,Ez⟩⟩
    have Uj : v.val∈(ea j).source := (cell j).OE (inRoom j v Jw)
    have same : v.val=z := by rw [←Ez,←W,(ea j).left_inv Uj]
    have vY : y.val∈𝒴 := by rw [Ey,←same,←Eq]; exact k.property
    exact ⟨ea i y.val,targ i y Hy vY,((ea i).left_inv ((cell i).OE (inRoom i y Hy))).trans Ey⟩
  let Fixed : Set O := N∩interior Shelf
  have fixedN : Fixed⊆N := inter_subset_left
  have normal (z : O) (Z : z∈N) : ∑ i∈(Finset.univ : Finset I),θ' i z=1 := by
    change ∑ i∈F.attach,θ i.val z=1
    exact (Finset.sum_attach F (fun i : L'=>θ i z)).trans (weights z Z).2
  have native (i : I) : ra i∈atlas SpaceModel O∧(ra i).source=Subtype.val ⁻¹' (ea i).source∧
      (∀ z : O,ra i z=ea i z.val)∧(ea i).source⊆O := ⟨raAtlas i,raSrc i,raRead i,eaO i⟩
  have baseDonor (i : I) (z : SpaceModel) (Z : z∈Kt i) :
      |movedQ ((ea i).symm z)-u i z|≤(NativePrice i).tube/2 := by
    rw [←mdRead i z ((cell i).target_in_domain Z)]
    exact (band i z ((cell i).target_in_domain Z)).1
  have stock (i : I) (_ : i∈(Finset.univ : Finset I)) (b : ℝ) (bp : 0<b) :
      ∃ h : SpaceModel→ℝ,
        (∀ z∈N,z∈tsupport (θ' i)→ContDiffAt ℝ ∞ h (ea i z.val))∧
        (∀ z∈Fixed,z∈tsupport (θ' i)→h (ea i z.val)=movedO z)∧
        ∀ z∈Kt i,DifferentiableAt ℝ h z∧|h z-movedQ ((ea i).symm z)|≤b∧
          ∀ v : ActualS1NativeProductModel,‖v‖=1→g i (h z,z) v v≤0→g i (h z,z) v (1,0)≤0→
            μ≤v.1-fderiv ℝ h z v.2 := by
    obtain ⟨h,kind,pay⟩ := donors i b bp
    have exactCell (z : O) (Z : z∈tsupport (θ' i)) (E : Exact i) : z.val∈𝒴 := by
      have p := (cellP i ((cell i).OV (inRoom i z Z)))
      obtain ⟨w,W,Eq⟩ := p
      have ww : w=z := Subtype.ext Eq
      have re : z∈Window∩(if i.val.val∈Shelf then Zero else Shelfᶜ) := ww ▸ W
      have Z' : z∈(if Exact i then Zero else Shelfᶜ) := re.2
      have xZ : z∈Zero := by simpa only [ite_eq_left E] using Z'
      exact ⟨interior_subset (KG (interior_subset re.1)),subset_closure ((ZeroV xZ).2)⟩
    refine ⟨h,?_,?_,?_⟩
    · intro z _ Z
      rcases kind with ⟨exc,_⟩|⟨_,smooth⟩
      · exact (pay _ (targ i z Z (exactCell z Z exc))).1
      · exact smooth.contDiffAt
    · intro z Q Z
      have E : Exact i := onlyExact z (interior_subset Q.2) i.val i.property Z
      have sameValue : h=u i := kind.elim And.right (fun r=>(r.1 E).elim)
      have tz := targ i z Z (exactCell z Z E)
      have eqval : (ea i).symm (ea i z.val)=z.val := (ea i).left_inv ((cell i).OE (inRoom i z Z))
      have flat : movedNative i (ea i z.val)=u i (ea i z.val) := by
        simp [movedNative,exactT i E _ tz]
      have M := mdRead i _ ((cell i).target_in_domain tz)
      rw [flat,eqval,Mqread z] at M
      exact sameValue.symm ▸ M
    · intro z Z
      obtain ⟨smooth,error,_,cone⟩ := pay z Z
      exact ⟨smooth.differentiableAt (by simp),
        (mdRead i z ((cell i).target_in_domain Z)) ▸ error,cone⟩
  have Blending := actualS1_one_finite_true_native_approximation_family_supplies_its_own_fitted_physical_smooth_blend
    (H:=H) B.s1physical G.V G.U G.φ G.r G.T B.catalogue.data.τ B.catalogue.data.τ_read
    B.s1E B.s1Past B.s1Fut B.s1D G.baseT2
  unfold ActualS1FittedPhysicalSmoothBlendContract at Blending
  obtain ⟨ν,νp,blend⟩ :=
    Blending O (Finset.univ : Finset I) N Fixed No fixedN ea ra native (fun i j=>trans (ind i) (ind j)) W R
      Kp Y Yplus Kt Receiver w NativePrice (fun i=>(cell i).matrixRoom)
      (fun i=>(cell i).target_in_writer) (fun i=>(eR i).trans (cell i).target_in_writer) RecC
      (fun i=>(image_mono (eR i)).trans ((cell i).read_active_visible_target).2.1)
      (fun i=>((cell i).read_active_visible_target).2.1)
      (fun i=>(eR i).trans (cell i).target_in_domain) (fun i=>(cell i).target_in_domain) reCN θ'
      normal (fun z Z i _=>(weights z Z).1 i.val i.property)
      (fun i _=>(pres i).2.2.2.2.2.2.1) (fun i=>(pres i).2.2.2.2.2.1)
      supportSrc supportFit movedO movedQ Mqread
      (fun i z Z=>baseDonor i z (eR i Z)) baseDonor μ μp stock
  obtain ⟨h,hS,hF,hPrice⟩ := blend d dp
  obtain ⟨bump,bumpS,bumpN,_,bumpOne,_,_⟩ :=
    actualS1_the_same_native_base_has_a_smooth_cutoff_with_constant_germs_on_the_inner_core_and_the_unchanged_outside
      L' N L'C No LN
  let height (q : 𝒴) := B.s1old q+bump (jy q)*(h (jy q)-B.s1old q)
  have oldC : Continuous B.s1old :=
    B.catalogue.data.actual_old_clock_reads_one_continuous_height_on_the_same_closed_visible_base
  have hC : Continuous height := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases Q : jy y∈N
    · have bc : ContinuousAt (bump∘jy) y := bumpS.continuous.continuousAt.comp jyC.continuousAt
      have hc : ContinuousAt (h∘jy) y :=
        (hS.continuousOn.continuousAt (No.mem_nhds Q)).comp jyC.continuousAt
      exact oldC.continuousAt.add (bc.mul (hc.sub oldC.continuousAt))
    · have ns : jy y∉tsupport bump := fun B=>Q (bumpN B)
      apply oldC.continuousAt.congr
      filter_upwards [jyC.continuousAt.tendsto.eventually
        ((isClosed_tsupport bump).isOpen_compl.eventually_mem ns)] with z P
      have flat : bump (jy z)=0 := notMem_support.mp (fun h=>P (subset_closure h))
      simp [height,flat]
  have germ (y : 𝒴) (Y : y∈L₀) : height=ᶠ[𝓝 y]h∘jy := by
    filter_upwards [jyC.continuousAt.tendsto.eventually (bumpOne (jy y) ⟨y,Y,rfl⟩)] with z Z
    have one : bump (jy z)=1 := Z
    simp only [height,one,one_mul,Function.comp_apply]
    ring
  have atReceiv (z : O) (Z : z∈L') : ∃ i : I,z∈tsupport (θ' i) := by
    by_contra! none
    have H : ∑ i∈(Finset.univ : Finset I),θ' i z=0 :=
      Finset.sum_eq_zero (fun i _=>notMem_support.mp (fun h=>none i (subset_closure h)))
    have c := normal z (LN Z)
    rw [H] at c
    exact zero_ne_one c
  have hErr (y : 𝒴) (Y : y∈L₀) : |height y-movedY y|≤d := by
    obtain ⟨i,act⟩ := atReceiv (jy y) ⟨y,Y,rfl⟩
    have rr : ea i y.val∈Receiver i := ⟨y.val,⟨jy y,⟨⟨y,Y,rfl⟩,act⟩,rfl⟩,rfl⟩
    have Js : jy y∈(ra i).source := by rw [raSrc i]; exact (cell i).OE (inRoom i (jy y) act)
    have E : (ra i).symm (ea i y.val)=jy y := by rw [←raRead i (jy y),(ra i).left_inv Js]
    have b := (hPrice i (Finset.mem_univ i) _ rr).1
    change |h ((ra i).symm (ea i y.val))-movedO ((ra i).symm (ea i y.val))|≤d at b
    have f : height y=h (jy y) := (germ y Y).eq_of_nhds
    rwa [E,Mread y,←f] at b
  obtain ⟨err,up,down⟩ := signs height hErr
  refine ⟨height,hC,err,up,down,?_,?_⟩
  · intro y Y
    have YL : y∈L₀ := (oldA y Y).1
    have out : jy y∈Fixed := Akeep ⟨y,Y,rfl⟩
    filter_upwards [germ y YL,jyC.continuousAt.tendsto.eventually
      ((No.inter isOpen_interior).eventually_mem out)] with v E hy
    calc
      height v=h (jy v) := E
      _=movedO (jy v) := hF hy
      _=B.s1old v := by
        rw [Mread v]
        have Z := shZero (interior_subset hy.2)
        simp [movedY,zero _ Z]

  · intro y Y
    have YL : y∈L₀ := Y
    obtain ⟨i,act⟩ := atReceiv (jy y) ⟨y,YL,rfl⟩
    let z := ea i y.val
    have rz : z∈Receiver i := ⟨y.val,⟨jy y,⟨⟨y,YL,rfl⟩,act⟩,rfl⟩,rfl⟩
    have Ys : jy y∈(ra i).source := by rw [raSrc i]; exact (cell i).OE (inRoom i (jy y) act)
    have iz : z=ra i (jy y) := by change ea i (jy y).val=ra i (jy y); exact (raRead i (jy y)).symm
    have hZ : (ra i).symm z=jy y := by rw [iz,(ra i).left_inv Ys]
    have zt : z∈(ra i).target := (raInv i z ((cell i).target_in_writer (eR i rz))).1
    let H' := h∘(ra i).symm
    have Hread : height y=H' z := by
      change height y=h ((ra i).symm z)
      rw [hZ]
      exact (germ y YL).eq_of_nhds
    obtain ⟨_,QP,margin⟩ := hPrice i (Finset.mem_univ i) z rz
    have pay : (height y,z)∈(W i).J×ˢ(R i).Z :=
      (cell i).matrixRoom (Hread.symm ▸ QP)
    have HS : ∃ D : Set SpaceModel,IsOpen D∧z∈D∧ContDiffOn ℝ ∞ H' D := by
      have fS := contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) (raAtlas i))
      let D := (ra i).target∩(ra i).symm ⁻¹' N
      have DO : IsOpen D := (ra i).continuousOn_symm.isOpen_inter_preimage (ra i).open_target No
      have point : z∈D := ⟨zt,reCN i rz⟩
      have hs : ContDiffOn ℝ ∞ H' D :=
        contMDiffOn_iff_contDiffOn.mp (hS.comp (fS.mono inter_subset_left) inter_subset_right)
      exact ⟨D,DO,point,hs⟩
    have readGerm : ∀ᶠ y' in 𝓝 y,height y'=H' (ea i y'.val) := by
      filter_upwards [germ y YL,jyC.continuousAt.tendsto.eventually
        ((ra i).open_source.eventually_mem Ys)] with p E S
      change height p=h ((ra i).symm (ea i p.val))
      rw [←raRead i (jy p),(ra i).left_inv S]
      exact E
    have WEs : (W i).O⊆(ea i).source := by
      intro p P
      have v : p∈(ea i).symm '' (R i).Z := (R i).Oread ▸ P
      obtain ⟨u,U,E⟩ := v
      exact E ▸ (ea i).map_target ((R i).ZE U)
    refine ⟨ea i,W i,R i,(cell i).O,H',(cell i).Oo,inRoom i (jy y) act,(cell i).OW,WEs,
      pay,(cell i).inverse,HS,Hread.symm,readGerm,ν,νp,?_⟩
    intro v VN Vq Vt
    have sq : g i (H' z,z) v v≤0 := by rw [←Hread]; exact Vq
    have st : g i (H' z,z) v (1,0)≤0 := by rw [←Hread]; exact Vt
    exact margin v VN sq st

end ActualS1RawCatalogueWithOriginalOpenLabelBuffer
end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_its_same_original_clocked_gamma_has_one_smooth_height_with_strict_open_smooth_receivers_and_both_artificial_rim_signs
