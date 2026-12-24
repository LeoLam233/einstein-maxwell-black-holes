import TOD4_TOD5_S1_ACTUAL_EACH_EXACT_WEAK_CONTACT_OWNS_ONE_COMPACT_WRITING_BAND_OF_ITS_SAME_SIGNED_SECOND_CLOCK_R2
import TOD4_TOD5_S1_ACTUAL_ONE_COMPACT_TRUE_WRITER_PAYS_A_UNIFORM_SECOND_CLOCK_CONORMAL_USING_ITS_OWN_REAL_LABELS_R2
import TOD4_TOD5_S1_ACTUAL_THE_SAME_CLOSED_WEAK_CUT_ROOM_PAYS_ITS_REAL_SMOOTHING_METRIC_ON_EVERY_INNER_COMPACT_CONVEX_BUFFER_R7
namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 15000000 in
/-- All prices of the true compact receiving room. The literal
physical vertical, the Lipschitz metric, the margin of the actual
signed second clock, and its two magnitude bounds hold on the same
compact working ball. In the closed visible band its clock value
is that of the original copied point, even where the ambient
projection is not globally injective. -/
theorem actualS1_one_genuine_old_contact_pays_its_same_compact_cone_metric_and_signed_clock_prices
    (H : ClassificationInput (M:=M) (S:=S)) (V : (q : M)→TVec q) (Q : Set M) (π : M→M)
    (width : ActualS1FirstThickeningPhysicalWidth H Q π V)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    {U : Set Q} {φ : ℝ×Q→Q} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : Q→ℝ}
    {E P T : Set Q} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H (π∘(Subtype.val : Q→M)) V U φ r A τ E P T D e W)
    (Inv : ∀ q∈W.J×ˢN.Z,ContDiffAt ℝ ∞ N.F.symm (N.F q))
    (B : OpenPartialHomeomorph Q M) (B₀ : Set Q) (BO : IsOpen B₀) (BS : B₀⊆B.source)
    (read : EqOn (π∘(Subtype.val : Q→M)) B B.source) (m : M)
    (τ₂ : Q→ℝ) (τS : ContMDiffOn STModel RModel ∞ (τ₂∘B.symm) (B '' B₀))
    (clock : ∀ q∈B₀,∀ v : SpaceTimeModel,
      let p := extChartAt STModel m
      let z := p (π q.val)
      let G := coordTensor H.g m
      let h := H.actualS1AuxiliaryWrittenMetric V m
      chartB h z v v=1→chartB G z v v≤0→chartB G z v (writtenTime V m z)≤0→
        (1/2:ℝ)≤fderiv ℝ (τ₂∘B.symm∘p.symm) z v)
    (x : SpaceModel) (XZ : x∈N.Z) (XG : N.lo x≤N.hi x)
    (center : let s := W.h∘e.symm; W.f (s x) (e.symm x)∈B₀∧π (W.f (s x) (e.symm x)).val∈(extChartAt STModel m).source) :
    let s := W.h∘e.symm
    let C := N.Z∩{y|N.lo y≤N.hi y}
    let w := (((τ₂∘B.symm)∘(extChartAt STModel m).symm)∘H.rechart N.m m)∘N.F
    let g := actualS1NativeProductMetric (coordTensor H.g N.m) N.F
    ∃ a>0,∃ c>0,∃ κ>0,∃ L : NNReal,∃ T≥0,∃ B'≥0,
      let K := closedBall (s x,x) a
      K⊆W.J×ˢN.Z ∧ LipschitzOnWith L g K ∧
      (∀ q∈K,q.2∈C→w q=τ₂ (W.f q.1 (e.symm q.2))) ∧
      ∀ q∈K,ContDiffAt ℝ ∞ w q∧|w q|≤T∧|fderiv ℝ w q (1,0)|≤B'∧
        g q (1,0) (1,0)<0 ∧ (∀ v,g q (1,0) v=g q v (1,0)) ∧
        (∀ v : ActualS1NativeProductModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→g q v (1,0)≤ -2*κ)∧
        ∀ v : ActualS1NativeProductModel,g q v v≤0→g q v (1,0)<0→c*‖v‖≤fderiv ℝ w q v := by
  intro s C w g
  let p := extChartAt STModel N.m
  let e' := extChartAt STModel m
  let Y := (B '' B₀)∩e'.source
  let b := fun q : ActualS1NativeProductModel=>p.symm (N.F q)
  let d := (τ₂∘B.symm)∘e'.symm
  let O := W.J×ˢN.Z
  let I := p.target∩p.symm ⁻¹' Y
  let O' := O∩N.F ⁻¹' I
  obtain ⟨YO,a,a₀,KO,readK,sameK⟩ :=
    N.actual_same_original_weak_contact_pays_one_compact_product_neighborhood_of_its_real_second_clock_chart
      B B₀ BO BS read m x XZ XG center
  let K := closedBall (s x,x) a
  have KC : IsCompact K := isCompact_closedBall _ _
  have OO : IsOpen O := W.Jo.prod N.Zo
  have OS : O⊆N.F.source := fun q Q=>(N.native q Q).1
  have FS : ContDiffOn ℝ ∞ N.F O := fun q Q=>(N.native q Q).2.1.contDiffWithinAt
  have IO : IsOpen I := (continuousOn_extChartAt_symm N.m).isOpen_inter_preimage (isOpen_extChartAt_target N.m) YO
  have O'O : IsOpen O' := FS.continuousOn.isOpen_inter_preimage OO IO
  have K' : K⊆O' := by
    intro q Q'
    have R := readK q Q'
    refine ⟨KO Q',⟨?_,R.1.1⟩⟩
    rw [R.2.2.2]
    exact p.map_source R.1.2
  have rechartRead (q : ActualS1NativeProductModel) (Q' : q∈O') :
      H.rechart N.m m (N.F q)=e' (b q) := by
    calc
      H.rechart N.m m (N.F q)=H.rechart N.m m (p (b q)) := congrArg (H.rechart N.m m) (p.right_inv Q'.2.1).symm
      _=e' (b q) := H.rechart_val (p.map_target Q'.2.1) m
  have eqW (q : ActualS1NativeProductModel) (Q' : q∈O') : w q=(τ₂∘B.symm) (b q) := by
    change (τ₂∘B.symm) (e'.symm (H.rechart N.m m (N.F q)))=_
    rw [rechartRead q Q',e'.left_inv Q'.2.2.2]
  have τSp : ContDiffOn ℝ ∞ ((τ₂∘B.symm)∘p.symm) I :=
    contMDiffOn_iff_contDiffOn.mp ((τS.mono (show Y⊆B '' B₀ from inter_subset_left)).comp
      ((contMDiffOn_extChartAt_symm N.m).mono (show I⊆p.target from inter_subset_left)) (fun _ Z=>Z.2))
  have wS : ContDiffOn ℝ ∞ w O' :=
    (τSp.comp (FS.mono inter_subset_left) (fun _ Z=>Z.2)).congr (fun q Q'=>eqW q Q')
  have wC : ContinuousOn w K := wS.continuousOn.mono K'
  obtain ⟨t,tb⟩ := KC.exists_bound_of_continuousOn wC
  have dw : ContinuousOn (fderiv ℝ w) K := (wS.continuousOn_fderiv_of_isOpen O'O (by simp)).mono K'
  obtain ⟨b',b'B⟩ := KC.exists_bound_of_continuousOn (dw.clm_apply
    (continuousOn_const : ContinuousOn (fun _ : ActualS1NativeProductModel=>((1,0):ActualS1NativeProductModel)) K))
  obtain ⟨⟨L,LL⟩,⟨κ,κ₀,cc⟩,tt,which⟩ :=
    actualS1_same_closed_weak_physical_room_supplies_its_smoothing_metric_on_each_inner_compact_buffer
      H (π∘(Subtype.val : Q→M)) V U φ r A τ E P T D e W N Inv K KC (convex_closedBall _ _) KO
  let copy (q : K) : Q := B.symm (b q.val)
  have copyRead (q : K) :
      π (copy q).val∈Y∩p.source∩e'.source ∧ N.F q.val=p (π (copy q).val) := by
    have R := readK q.val q.property
    have E : π (copy q).val=b q.val := R.2.2.1
    rw [E]
    exact ⟨⟨R.1,R.1.1.2⟩,R.2.2.2⟩
  obtain ⟨c,c₀,margin⟩ :=
    actualS1_from_one_true_compact_written_product_and_its_own_copied_label_clock_window_the_physical_second_clock_has_uniform_conormal
      H V Q π width VS N.F O K OO KC KO OS FS (fun q Z=>Inv q (KO Z)) N.m m Y YO (τ₂∘B.symm)
      (τS.mono inter_subset_left) copy copyRead
      (fun q v av gv nv=>clock (copy q) (readK q.val q.property).2.1 v av gv nv)
      (fun q Q' v gv fv=>
        (which q (KO Q') v (by
          intro H'
          subst v
          simp [actualS1NativeProductMetric] at fv)).mp ⟨gv,fv⟩)
  refine ⟨a,a₀,c,c₀,κ,κ₀,L,|t|,abs_nonneg _,|b'|,abs_nonneg _,KO,LL,?_,?_⟩
  · intro q Q' Z
    calc
      w q=(τ₂∘B.symm) (b q) := eqW q (K' Q')
      _=τ₂ (W.f q.1 (e.symm q.2)) := congrArg τ₂ (sameK q Q' Z)
  · intro q Q'
    refine ⟨wS.contDiffAt (O'O.mem_nhds (K' Q')),?_,?_,(tt q (KO Q')).1,
      (tt q (KO Q')).2,cc q Q',(margin q Q').2⟩
    · exact ((show |w q|≤t from tb q Q')).trans (le_abs_self _)
    · exact ((show |fderiv ℝ w q (1,0)|≤b' from b'B q Q')).trans (le_abs_self _)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_genuine_old_contact_pays_its_same_compact_cone_metric_and_signed_clock_prices
