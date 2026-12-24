import C30RSeatSpin.OriginalPhysicalTheSamePositiveGaussGeometryAndLocalReflectionsDetermineEverySeamOverlapAndTheActualDoubleAtlas
import C30RSeatSpin.OriginalPhysicalTheActualFiniteCrossingAndItsLiteralPositiveGaussChartsAreCompatibleThroughOnePhysicalSectionR2
import C30RSeatSpin.OriginalPhysicalTheSameFiniteRegularChartsOrientTheWholeActualSpinDoubleWithoutAnyOffRoomFieldChoiceR2
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredGaussSpinExtendsOnlyItsOffChartCoframeRepresentativeForTheActualFiniteDouble
import C30RSeatSpin.OriginalPhysicalTheSamePositiveHalfSpinUsesItsTrueCoframeAndAlignsOnlyTheUnwrittenCoordinatesForTheDoubledDiracCut

/-! The original topological double may be constructed using the original
compact collar height. A local final regular graph chart need not retain
that scale. Its exact sign reads the same positive page, and its own odd
normal and genuine reflection allow the same spatial tensors to glue
across zero. This does not change the physical section, the topology of
its seam, or the already measured positive Spin and ADM frames. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

theorem the_literal_positive_side_sign_and_true_reflection_of_each_regular_chart_are_enough_to_glue_the_original_Gauss_double
    {X Q I E : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set X) (uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q) (C : ActualSpatialMetricAtlas Q)
    (cr : ∀ p q x,x∈(C.chart p).source→x∈(C.chart q).source→
      ContDiffAt ℝ ∞ (fun y=>C.chart q ((C.chart p).symm y)) (C.chart p x))
    (ρ : X≃ₜ X) (inv : ∀x,ρ (ρ x)=x)
    (sep : ∀x:X,x∈U → ρ x∉U)
    (K : I→ActualSpinMetricDoubleRoom X) (T : I→(SpaceModel≃L[ℝ](ℝ×E)))
    (positivePage : ∀i x,x∈(K i).chart.source → (x∈U ↔ 0<(T i ((K i).chart x)).1))
    (normalFlip : ∀i x,x∈(K i).chart.source →
      (T i ((K i).chart (ρ x))).1= -(T i ((K i).chart x)).1)
    (covers : ∀x,x∉U→ρ x∉U→∃i,x∈(K i).chart.source)
    (keeps : ∀i x,x∈(K i).chart.source→ρ x∈(K i).chart.source)
    (reflect : ∀i x,x∈(K i).chart.source→(K i).compatibleAt ((K i).copy ρ) x)
    (smooth : ∀i j x,x∈(K i).chart.source→x∈(K j).chart.source→
      ContDiffAt ℝ ∞ ((K j).chart ∘ (K i).chart.symm) ((K i).chart x)) :
    let O := actualSpinNativeOriginalDoubleInteriorRoom U uo e C
    (∀i p x,x∈(K i).chart.source→x∈(O p).chart.source→
      (O p).compatibleAt (K i) x ∧ (K i).compatibleAt (O p) x) →
    ∃ A : ActualSpatialMetricAtlas X,Nonempty (ActualNativeSpatialIsometry A ρ) ∧
      (∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U uo e C p ∧
        A.metric p.val=C.metric (e p)) ∧
      (∀p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
        (actualSpinOriginalChartInThePositiveHalf U uo e C p) ∧
        A.metric (ρ p.val)=C.metric (e p)) ∧
      (∀p q x,x∈(A.chart p).source→x∈(A.chart q).source→
        ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) ∧
      ∀x,x∉U→ρ x∉U→∃i,x∈(K i).chart.source ∧ A.chart x=(K i).chart ∧ A.metric x=(K i).gram := by
  intro O original
  have posPair (i j : I) (x:X) (hi:x∈(K i).chart.source) (hj:x∈(K j).chart.source)
      (u:x∈U) : (K i).compatibleAt (K j) x := by
    let p : U := ⟨x,u⟩
    have hp : x∈(O p).chart.source :=
      actual_spin_the_original_positive_chart_contains_its_actual_center U uo e C p
    exact ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x hi hp
      (original i p x hi hp).2 (original j p x hj hp).1
  have negPair (i j : I) (x:X) (hi:x∈(K i).chart.source) (hj:x∈(K j).chart.source)
      (u:ρ x∈U) : (K i).compatibleAt (K j) x := by
    have ri := keeps i x hi
    have rj := keeps j x hj
    have hiR : x∈((K i).copy ρ).chart.source := by
      rw [ActualSpinMetricDoubleRoom.copy_source]
      exact ri
    have hjR : x∈((K j).copy ρ).chart.source := by
      rw [ActualSpinMetricDoubleRoom.copy_source]
      exact rj
    have mid := ((K i).compatibleAt_copy (K j) ρ x).mpr (posPair i j (ρ x) ri rj u)
    have last := ((K j).compatibleAt_uncopy ρ inv x).mpr (reflect j (ρ x) rj)
    exact ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x hi hjR
      (ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x hi hiR (reflect i x hi) mid) last
  have off (i j : I) (x:X) (hi:x∈(K i).chart.source) (hj:x∈(K j).chart.source)
      (nz:(T i ((K i).chart x)).1≠0) : (K i).compatibleAt (K j) x := by
    by_cases h : 0<(T i ((K i).chart x)).1
    · exact posPair i j x hi hj ((positivePage i x hi).mpr h)
    · have neg : (T i ((K i).chart x)).1<0 := lt_of_le_of_ne (le_of_not_gt h) nz
      have hρ : ρ x∈U := (positivePage i (ρ x) (keeps i x hi)).mpr
        ((normalFlip i x hi).symm ▸ neg_pos.mpr neg)
      exact negPair i j x hi hj hρ
  have glue (i j : I) (x:X) (hi:x∈(K i).chart.source) (hj:x∈(K j).chart.source) :
      (K i).compatibleAt (K j) x :=
    the_same_actual_signed_spatial_chart_gram_relation_extends_from_nonzero_normal_to_its_original_finite_seam
      (T i) (K i) (K j) (fun y=>(T i ((K i).chart y)).1) (fun _ _=>rfl) (smooth i j)
      (fun y yi yj hr=>(off i j y yi yj hr).2) x hi hj
  exact actual_spin_the_one_original_metric_and_its_true_locally_overlapping_crossings_construct_the_exact_doubled_atlas_and_actual_isometry
    U uo e C cr ρ inv sep K covers glue keeps reflect original

#print axioms the_literal_positive_side_sign_and_true_reflection_of_each_regular_chart_are_enough_to_glue_the_original_Gauss_double
end
end EMClassification.Tod3.SpinEnd

namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic ChartCovariance
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

universe u v w a j m q
variable {S : Type u} {Ω : Type v} {I : Type w} {J : Type j} {M : Type m} {Q : Type q}
  [TopologicalSpace S] [T2Space S] [TopologicalSpace Ω] [CompactSpace Ω]
  [Fintype I] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace Q] [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
  {Z : Set M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 12000000 in
theorem the_same_actual_finite_limit_rooms_construct_the_original_double_and_keep_its_ADM_Spin_frame_from_the_page_signs_alone
    (Y : I→Type a) [∀i,TopologicalSpace (Y i)]
    (U : I→Set S) (uo : ∀i,IsOpen (U i)) (L a : I→ℝ) (ap : ∀i,0<a i)
    (small : ∀i,2*a i<L i) (sep : Pairwise fun i j=>Disjoint (U i) (U j))
    (orig : ∀i,U i≃ₜΩ×Ico (0:ℝ) (L i)) (room : ∀i,U i≃ₜY i×Ico (0:ℝ) (L i))
    (radius : ∀i x,(orig i x).2.val=(room i x).2.val) (angle : ∀i,Y i)
    (filled : ∀i (z : NativeChain (Y i) 1),nativeDel1 (Y i) z=0→
      ∃ c : NativeChain (Y i) 2,nativeDel2 (Y i) c=z) :
    let b := actualSpinOriginalFiniteCompactBoundaryHeight U L a orig
    let X := ActualSpinCompactHeightDouble b
    let s := actualSpinSignedCompactHeightDouble b
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let Pos : Set X := {x|0<s x}
    let po : IsOpen Pos := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    ∀ (pn : Nonempty Pos),letI : Nonempty Pos := pn
    ∀ (e : Pos≃ₜ Q) (C : ActualSpatialMetricAtlas Q) (o : RestActualSpatialClosedOrientedTwo C)
      (P : RestActualNativeSection C Z) (g : MetricField M) (F₀ : ActualC30RMarkedSpinLift C) (p₀ : Q)
      (L₀ : ActualGenuineWholeTailSpinFrame F₀ (C.chart p₀))
      (K : J→ActualSpinMetricDoubleRoom X) (T : J→(SpaceModel≃L[ℝ](ℝ×E))),
    let k (i : J) := actualSpinOnlyThePositivePartOfTheSameFiniteCrossing Pos po e (K i).chart
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p,SimplyConnectedSpace (C.chart p).source) →
    (∀p y,y∈(C.chart p).target→C.metric p y=P.nativeForm g p y) →
    (∀p y,y∈(C.chart p).target → o.sign p y*o.sign p y=1) →
    (∀p y,y∈(C.chart p).target→
      F₀.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p (C.chart p p)) (C.metric p y)) →
    (∀p y,y∈(C.chart p).target→∀i j,C.metric p y i j=C.metric p y j i) →
    (∀p y,y∈(C.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p y) v) →
    (∀i,ContMDiffOn CutModel NativeSpaceModel ∞ (k i) (k i).source) →
    (∀i,ContMDiffOn NativeSpaceModel CutModel ∞ (k i).symm (k i).target) →
    (∀i y,y∈(k i).target→(K i).gram y=restMassActualNativeSpatialSectionPull (P.lift ∘ (k i).symm) g y) →
    (∀i y,(T i y).1=y 0) →
    (∀i x,x∈(K i).chart.source → (x∈Pos ↔ 0<(K i).chart x 0)) →
    (∀i,Convex ℝ (K i).chart.target) →
    (∀i y,y∈(K i).chart.target→∀r l,(K i).gram y r l=(K i).gram y l r) →
    (∀i y,y∈(K i).chart.target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic ((K i).gram y) v) →
    (∀x,x∉Pos→ρ x∉Pos→∃i,x∈(K i).chart.source) →
    (∀i x,x∈(K i).chart.source→ρ x∈(K i).chart.source) →
    (∀i x,x∈(K i).chart.source→(K i).chart (ρ x)=actualGraphFaceReflect ((K i).chart x)) →
    (∀i x,x∈(K i).chart.source→(K i).compatibleAt ((K i).copy ρ) x) →
    (∀i j x,x∈(K i).chart.source→x∈(K j).chart.source→
      ContDiffAt ℝ ∞ ((K j).chart ∘ (K i).chart.symm) ((K i).chart x)) →
    ∃ (A : ActualSpatialMetricAtlas X) (G : ActualC30RMarkedSpinLift A) (h : X→ℝ)
      (F : ActualC30RMarkedSpinLift C) (L' : ActualGenuineWholeTailSpinFrame F (C.chart p₀)),
      ActualNativeSpatialIsometry A ρ ∧ L'.Q=L₀.Q ∧ F.lift=F₀.lift ∧
      (∀p y,y∈(C.chart p).target→F.coframe p y=F₀.coframe p y) ∧
      (∀p : Pos,A.chart p.val=actualSpinOriginalChartInThePositiveHalf Pos po e C p ∧
        A.metric p.val=C.metric (e p) ∧ G.coframe p.val=F.coframe (e p)) ∧
      (∀p : Pos,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
        (actualSpinOriginalChartInThePositiveHalf Pos po e C p) ∧ A.metric (ρ p.val)=C.metric (e p)) ∧
      (∀p,h p=1 ∨ h p= -1) ∧
      (∀p y,G.coframe p y=actualPhysicalOrientedSpinCoframe (h p) (A.metric p y)) ∧
      (∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) ∧
      (∀p y,y∈(A.chart p).target→(∀i j,A.metric p y i j=A.metric p y j i) ∧
        ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) ∧
      (∀x,x∉Pos→ρ x∉Pos→∃i,x∈(K i).chart.source ∧ A.chart x=(K i).chart ∧ A.metric x=(K i).gram) := by
  classical
  intro b X s ρ Pos po pn
  letI : Nonempty Pos := pn
  intro e C o P g F₀ p₀ L₀ K T k cf cb cSC cGram unit oldMark csym cpos
    kf kb kGram axis positivePage cv ksym kpos covers keeps flip parity smooth
  have inv (x:X) : ρ (ρ x)=x := Subtype.ext (Prod.ext rfl (neg_neg _))
  have anti (x:X) : s (ρ x)= -s x := rfl
  have cr (u v x : Q) (xu:x∈(C.chart u).source) (xv:x∈(C.chart v).source) :
      ContDiffAt ℝ ∞ (fun y=>C.chart v ((C.chart u).symm y)) (C.chart u x) := by
    have c₀ := (cb u).contMDiffAt ((C.chart u).open_target.mem_nhds ((C.chart u).map_source xu))
    have c₁ : ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart v) ((C.chart u).symm (C.chart u x)) := by
      rw [(C.chart u).left_inv xu]
      exact (cf v).contMDiffAt ((C.chart v).open_source.mem_nhds xv)
    exact contMDiffAt_iff_contDiffAt.mp (c₁.comp _ c₀)
  have separate (x:X) (hx:x∈Pos) : ρ x∉Pos := by
    change 0<s x at hx
    change ¬(0<s (ρ x))
    rw [anti]
    linarith only [hx]
  have pnRead (i:J) (x:X) (hx:x∈(K i).chart.source) :
      x∈Pos ↔ 0<(T i ((K i).chart x)).1 := by
    rw [axis]
    exact positivePage i x hx
  have nf (i:J) (x:X) (hx:x∈(K i).chart.source) :
      (T i ((K i).chart (ρ x))).1= -(T i ((K i).chart x)).1 := by
    simp only [axis,flip i x hx,actualGraphFaceReflect_slot]
    simp [actualGraphFaceSign]
  obtain ⟨A,⟨Aisom⟩,hp,hn,tr,seam⟩ :=
    the_literal_positive_side_sign_and_true_reflection_of_each_regular_chart_are_enough_to_glue_the_original_Gauss_double
      Pos po e C cr ρ inv separate K T pnRead nf covers keeps parity smooth
      (fun i=>the_one_actual_physical_section_makes_its_signed_finite_crossing_compatible_in_both_directions_with_every_literal_original_positive_Gauss_room
        Pos po e C P g cf cb cGram (K i) (kf i) (kb i) (kGram i))
  have hs (p : Pos) := (hp p).1
  have hm (p : Pos) := (hp p).2
  have ns (p : Pos) := (hn p).1
  have nm (p : Pos) := (hn p).2
  have aSC := the_same_actual_finite_double_has_its_simply_connected_chart_sources_from_its_unchanged_positive_atlas_and_only_local_convex_crossing_targets
    A Pos po e C ρ inv K hs ns cSC (fun x ax bx=>by
      obtain ⟨i,hi,he,_⟩:=seam x ax bx
      exact ⟨i,hi,he⟩) cv
  have ab (x y) (hy:y∈(A.chart x).target) :
      (∀i j,A.metric x y i j=A.metric x y j i) ∧ ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric x y) v := by
    by_cases u : x∈Pos
    · let p : Pos := ⟨x,u⟩
      have Y : y∈(C.chart (e p)).target := by
        change y∈(A.chart p.val).target at hy
        rwa [hs p,actual_spin_the_original_positive_chart_keeps_its_whole_written_target] at hy
      change (∀i j,A.metric p.val y i j=A.metric p.val y j i) ∧ _
      rw [hm p]
      exact ⟨csym _ _ Y,cpos _ _ Y⟩
    · by_cases v : ρ x∈Pos
      · let p : Pos := ⟨ρ x,v⟩
        have eq : ρ p.val=x := inv x
        have Y : y∈(C.chart (e p)).target := by
          rw [←eq,ns p,OpenPartialHomeomorph.trans_target] at hy
          rw [←actual_spin_the_original_positive_chart_keeps_its_whole_written_target Pos po e C p]
          exact hy.1
        rw [←eq,nm p]
        exact ⟨csym _ _ Y,cpos _ _ Y⟩
      · obtain ⟨i,_,hA,hM⟩ := seam x u v
        rw [hA] at hy
        rw [hM]
        exact ⟨ksym i y hy,kpos i y hy⟩
  have diff (p q : X) : ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q) := by
    intro y hy
    let x := (A.chart p).symm y
    have eq : A.chart p x=y := (A.chart p).right_inv hy.1
    exact ((eq ▸ tr p q x ((A.chart p).map_target hy.1) hy.2) :
      ContDiffAt ℝ ∞ (A.transition p q) y).contDiffWithinAt
  have geo (p : X) (u:p∉Pos) (v:ρ p∉Pos) : Nonempty (ActualFiniteRegularChartHandData A Pos ρ p) := by
    obtain ⟨i,_,hA,_⟩ := seam p u v
    refine ⟨⟨hA.symm ▸ cv i,?_,?_,?_⟩⟩
    · intro x hx
      rw [hA] at hx ⊢
      exact positivePage i x hx
    · intro x hx
      rw [hA] at hx ⊢
      exact keeps i x hx
    · intro x hx
      rw [hA] at hx ⊢
      exact flip i x hx
  obtain ⟨W,Lw,wmark,wSame,wLift,wAdm,_⟩ :=
    the_actual_Gauss_Spin_and_its_uncut_ADM_frame_keep_their_physical_values_while_extending_only_the_coframe_off_its_chart_targets
      C o F₀ (fun p=>o.sign p (C.chart p p)) cSC (fun _=>rfl) oldMark (C.chart p₀) L₀
  obtain ⟨G,h,hunit,hread,hmark⟩ :=
    the_same_original_marked_spin_and_its_true_regular_finite_chart_reflections_construct_the_whole_double_without_any_off_room_spacetime_fields
      Y U uo L a ap small sep orig room radius angle filled pn A e C o W hs hm ns nm cSC unit
      wmark geo aSC (fun p y hy=>(ab p y hy).1) (fun p y hy=>(ab p y hy).2) diff
  have onTarget (p : Pos) (y : SpaceModel) (hy:y∈(C.chart (e p)).target) :
      G.coframe p.val y=W.coframe (e p) y := by
    rw [hmark,(hread p).1,hm,wmark,
      the_original_locally_constant_chart_hand_is_its_literal_centre_mark_throughout_the_same_connected_target
        o cSC (e p) y hy]
  obtain ⟨F,frame,fLift,fSame,_⟩ :=
    the_one_actual_positive_half_spin_keeps_its_native_lifts_and_gradients_while_aligning_only_the_off_target_coframe_representatives_for_the_signed_dirac_cut
      A C G W Pos e onTarget
  obtain ⟨Lf,eqLf⟩ :=
    the_same_actual_marked_adm_tail_quaternion_frame_is_preserved_by_changing_only_unwritten_coframe_representatives
      W F fSame fLift (C.chart p₀) Lw
  exact ⟨A,G,h,F,Lf,Aisom,eqLf.trans wAdm,fLift.trans wLift,
    fun p y hy=>(fSame p y hy).trans (wSame p y hy),fun p=>⟨hs p,hm p,frame p⟩,
    hn,hunit,hmark,diff,ab,seam⟩

#print axioms the_same_actual_finite_limit_rooms_construct_the_original_double_and_keep_its_ADM_Spin_frame_from_the_page_signs_alone
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
