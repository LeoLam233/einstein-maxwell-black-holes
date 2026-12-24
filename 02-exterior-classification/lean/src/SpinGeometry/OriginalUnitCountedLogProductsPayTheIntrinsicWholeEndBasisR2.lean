import C30RTod5TheSameUnitCountedPhysicalEndRosterSuppliesOneOuterLogAllInnerLogsAndEveryLateCompactCutR4
import C30RSeatSpin.IntrinsicPhysicalEndBijection
import TOD2_C30R_ACTUAL_THE_REAL_PRODUCT_ITSELF_PAYS_CONNECTED_COMPACT_ESCAPE_AND_ONE_DEEP_MATCHED_SEQUENCE_FIXES_ITS_LABEL_M475

/-!
The same counted material ends and selected old far label supply a full
intrinsic end basis. Depth is raised only within the already chosen actual
product charts. Any other genuine end book which approaches the very same
old far labels must match the distinguished label in this basis, even when
its radial coordinate is different.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Tod4 Recovery EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

private theorem original_log_row_image {Q Y:Type*} [TopologicalSpace Q]
    [TopologicalSpace Y] (e:OpenPartialHomeomorph Q (ℝ×Y))
    (f b:ℝ) (fb:f≤b) (et:e.target=Ioi f ×ˢ (univ:Set Y)) :
    c30rTod5ActualLogStrictDeep e b = e.symm '' (Ioi b ×ˢ (univ:Set Y)) := by
  ext q
  constructor
  · intro h
    exact ⟨e q,⟨h.2,mem_univ _⟩,e.left_inv h.1⟩
  · rintro ⟨w,hw,rfl⟩
    have wT:w∈e.target := by rw [et];exact ⟨fb.trans_lt hw.1,hw.2⟩
    exact ⟨e.map_target wT,by rw [e.right_inv wT];exact hw.1⟩

private theorem original_log_row_connected_and_escapes {Q Y:Type*}
    [TopologicalSpace Q] [TopologicalSpace Y] [PreconnectedSpace Y] [Nonempty Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y)) (f b:ℝ) (fb:f<b)
    (et:e.target=Ioi f ×ˢ (univ:Set Y))
    (cl:IsClosed {q:Q | q∈e.source ∧ b≤(e q).1}) :
    (∀ n:ℕ,IsConnected (c30rTod5ActualLogStrictDeep e (b+(n:ℝ)))) ∧
    (∀ K:Set Q,IsCompact K→∃ n:ℕ,Disjoint (c30rTod5ActualLogStrictDeep e (b+(n:ℝ))) K) := by
  have h := kn_actual_the_true_original_open_product_its_single_closed_deep_tail_and_connected_angles_produce_all_later_connected_escapes
    e f b fb et cl
  constructor
  · intro n
    have bn:b≤b+(n:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    rw [original_log_row_image e f _ (fb.le.trans bn) et]
    obtain ⟨y⟩:= ‹Nonempty Y›
    have ny:(b+(n:ℝ)+1,y) ∈ Ioi (b+(n:ℝ)) ×ˢ (univ:Set Y) := by
      refine ⟨?_,mem_univ _⟩
      change b+(n:ℝ)<b+(n:ℝ)+1
      exact lt_add_one _
    exact ⟨⟨e.symm (b+(n:ℝ)+1,y),⟨(b+(n:ℝ)+1,y),ny,rfl⟩⟩,h.1 _ bn⟩
  · intro K c
    obtain ⟨d,db,dd⟩:=h.2 K c
    obtain ⟨n,nd⟩:=exists_nat_gt (d-b)
    have bd:d≤b+(n:ℝ):=by linarith only [nd]
    change Disjoint (e.symm '' (Ioi d ×ˢ (univ:Set Y))) K at dd
    rw [←original_log_row_image e f d (fb.le.trans db) et] at dd
    have hsub : c30rTod5ActualLogStrictDeep e (b+(n:ℝ)) ⊆ c30rTod5ActualLogStrictDeep e d := by
      intro q hq
      exact ⟨hq.1,bd.trans_lt hq.2⟩
    exact ⟨n,dd.mono hsub (fun _ hx=>hx)⟩

theorem complete_cofinal_basis_from_the_same_true_outer_and_inner_log_products
    {Q I Ω:Type*} [TopologicalSpace Q] [TopologicalSpace Ω] [PreconnectedSpace Ω] [Nonempty Ω]
    (Y:I→Type*) [∀i,TopologicalSpace (Y i)] [∀i,PreconnectedSpace (Y i)] [∀i,Nonempty (Y i)]
    (outer:OpenPartialHomeomorph Q (ℝ×Ω)) (inner:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (a b:ℝ) (lo base:I→ℝ) (ab:a<b) (lb:∀i,lo i<base i)
    (ot:outer.target=Ioi a ×ˢ (univ:Set Ω))
    (it:∀i,(inner i).target=Ioi (lo i) ×ˢ (univ:Set (Y i)))
    (oc:IsClosed {q:Q | q∈outer.source ∧ b≤(outer q).1})
    (ic:∀i,IsClosed {q:Q | q∈(inner i).source ∧ base i≤(inner i q).1})
    (different:Pairwise (fun i j=>Disjoint (inner i).source (inner j).source))
    (separate:∀i,Disjoint (inner i).source outer.source)
    (core:∀n:ℕ,IsCompact (c30rTod5ActualLogStrictDeep outer (b+(n:ℝ)) ∪
      ⋃i,c30rTod5ActualLogStrictDeep (inner i) (base i+(n:ℝ)))ᶜ) :
    ∃ B:CofinalPhysicalEndBasis Q (Option I),
      (∀n,B.tail none n=c30rTod5ActualLogStrictDeep outer (b+(n:ℝ))) ∧
      (∀i n,B.tail (some i) n=(inner i).symm '' (Ioi (base i+(n:ℝ)) ×ˢ (univ:Set (Y i)))) := by
  let V : Option I→ℕ→Set Q := fun j n=>j.elim
    (c30rTod5ActualLogStrictDeep outer (b+(n:ℝ)))
    (fun i=>c30rTod5ActualLogStrictDeep (inner i) (base i+(n:ℝ)))
  have ho:=original_log_row_connected_and_escapes outer a b ab ot oc
  have hi(i:I):=original_log_row_connected_and_escapes (inner i) (lo i) (base i) (lb i) (it i) (ic i)
  have op(j:Option I)(n:ℕ):IsOpen (V j n) := by
    cases j with
    | none => exact c30rTod5_own_log_strict_deep_open outer _
    | some i => exact c30rTod5_own_log_strict_deep_open (inner i) _
  have conn(j:Option I)(n:ℕ):IsConnected (V j n) := by
    cases j with
    | none => exact ho.1 n
    | some i => exact (hi i).1 n
  have anti(j:Option I):Antitone (V j) := by
    intro n m h q hq
    have leN:(n:ℝ)≤(m:ℝ):=Nat.cast_le.mpr h
    cases j with
    | none => exact ⟨hq.1,(show b+(n:ℝ)≤b+(m:ℝ) by linarith only [leN]).trans_lt hq.2⟩
    | some i => exact ⟨hq.1,(show base i+(n:ℝ)≤base i+(m:ℝ) by linarith only [leN]).trans_lt hq.2⟩
  have sep(j k:Option I)(ne:j≠k):Disjoint (V j 0) (V k 0) := by
    cases j with
    | none =>
      cases k with
      | none => exact (ne rfl).elim
      | some i => exact (separate i).symm.mono (fun _ hx=>hx.1) (fun _ hx=>hx.1)
    | some i =>
      cases k with
      | none => exact (separate i).mono (fun _ hx=>hx.1) (fun _ hx=>hx.1)
      | some j => exact (different (fun h=>ne (congrArg some h))).mono (fun _ hx=>hx.1) (fun _ hx=>hx.1)
  have cc(n:ℕ):IsCompact (⋃j,V j n)ᶜ := by
    have same:(⋃j,V j n) = c30rTod5ActualLogStrictDeep outer (b+(n:ℝ)) ∪
        ⋃i,c30rTod5ActualLogStrictDeep (inner i) (base i+(n:ℝ)) := by
      ext q
      constructor
      · intro h
        obtain ⟨j,h⟩:=mem_iUnion.mp h
        cases j with
        | none => exact Or.inl h
        | some i => exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
      · rintro (h|h)
        · exact mem_iUnion.mpr ⟨none,h⟩
        · obtain ⟨i,h⟩:=mem_iUnion.mp h
          exact mem_iUnion.mpr ⟨some i,h⟩
    rw [same]
    exact core n
  have esc(j:Option I)(K:Set Q)(ck:IsCompact K):∃ n,Disjoint (V j n) K := by
    cases j with
    | none => exact ho.2 K ck
    | some i => exact (hi i).2 K ck
  refine ⟨⟨V,op,conn,anti,sep,cc,esc⟩,fun _=>rfl,fun i n=>?_⟩
  exact original_log_row_image (inner i) (lo i) _ ((lb i).le.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))) (it i)

theorem the_original_far_labels_fix_the_distinguished_end_of_two_cofinal_books_without_identifying_depths
    {Q I J:Type*} [TopologicalSpace Q] (A:CofinalPhysicalEndBasis Q (Option I))
    (B:CofinalPhysicalEndBasis Q (Option J)) (U:Set Q)
    (outsideInner:∀i,Disjoint U (B.tail (some i) 0))
    (old:∃n,A.tail none n⊆U) :
    FollowsPhysicalLabel A B id none none := by
  obtain ⟨k,kU⟩:=old
  intro n
  obtain ⟨m,miss⟩:=A.missesCompact none (⋃i,B.tail i n)ᶜ (B.compactCore n)
  refine ⟨max k m,fun x hx=>?_⟩
  have xU:=kU (A.narrows none (le_max_left _ _) hx)
  have hh:x∈⋃i,B.tail i n := by
    by_contra no
    exact Set.disjoint_left.mp miss (A.narrows none (le_max_right _ _) hx) no
  obtain ⟨j,jh⟩:=mem_iUnion.mp hh
  cases j with
  | none => exact jh
  | some i => exact (Set.disjoint_left.mp (outsideInner i) xU (B.narrows (some i) (Nat.zero_le _) jh)).elim

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem the_same_counted_original_material_roster_and_selected_ADM_labels_own_one_intrinsic_cofinal_end_basis
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (onto:Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val))
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (v:∀i,↥(Ioo (0:ℝ) (D i).a)) (usable:∀i,(v i).val<(D i).use)
    (K:Set (OrbitSpace H.flow H.outside)) (ck:IsCompact K)
    (unique:
      let remote:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
      ∀q,q∉K→q∉H.actualOrbitProjection '' remote→
        Subsingleton ((i:edgeComponents R.sectionSet) × actualSourceBranchFibre (D i) (v i).val q)) :
    let Q:=OrbitSpace H.flow H.outside
    let I:=edgeComponents R.sectionSet
    ∃ (r:ℝ) (e:∀ i:I,OpenPartialHomeomorph Q (ℝ×↥i.val)) (base:I→ℝ)
      (B:CofinalPhysicalEndBasis Q (Option I)),
      R.R<r ∧
      (∀i n,B.tail (some i) n=(e i).symm '' (Ioi (base i+(n:ℝ)) ×ˢ (univ:Set ↥i.val))) ∧
      (∀i s,base i≤s→∀y:↥i.val, ∃ z:↥(Ioo (0:ℝ) (D i).a),
        z.val=Real.exp (-s) ∧ (e i).symm (s,y)=(D i).b (z,y)) ∧
      ∀i,Disjoint (H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖}) (B.tail (some i) 0) := by
  classical
  intro Q I
  obtain ⟨r,rR,t,E,e,Es,Et,_,inner,sep,far,b,hb,outerClosed,compact⟩:=
    c30rTod5_original_unit_count_supplies_one_AF_and_all_original_inner_logs_with_late_compact_physical_core
      R onto D v usable K ck unique
  let base := fun i:I => -Real.log (t i)+1
  have bd(i:I):-Real.log (t i)<base i:=lt_add_one _
  have pc(i:I):IsConnected i.val := by
    obtain ⟨l,hl⟩:=i.property
    have all := (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
    rw [←hl]
    exact all.2.2.1
  letI : ∀i:I,Nonempty (↥i.val) := fun i=>nonempty_subtype.mpr (pc i).1
  letI : ∀i:I,PreconnectedSpace (↥i.val) := fun i=>isPreconnected_iff_preconnectedSpace.mp (pc i).isPreconnected
  have dim : 1<Module.rank ℝ SpaceModel := by
    have ff:Module.finrank ℝ SpaceModel=3 := by simp [SpaceModel]
    rw [←Module.finrank_eq_rank,ff]
    norm_num
  letI : PreconnectedSpace ActualEndUnitSphere :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere dim (0:SpaceModel) 1)
  let w : SpaceModel := EuclideanSpace.single 0 (1:ℝ)
  letI : Nonempty ActualEndUnitSphere := ⟨⟨w,by
    change dist w 0=1
    simp [w,dist_zero_right]⟩⟩
  obtain ⟨B,Bout,Bin⟩:=complete_cofinal_basis_from_the_same_true_outer_and_inner_log_products
    (fun i:I=>↥i.val) E e (Real.log r) b (fun i=> -Real.log (t i)) base hb bd Et
    (fun i=>(inner i).2.2.1) (outerClosed b le_rfl)
    (fun i=>(inner i).2.2.2.1 _ (bd i)) sep far
    (fun n=>compact _ (le_add_of_nonneg_right (Nat.cast_nonneg n)) _ (fun i=>(bd i).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg n))))
  refine ⟨r,e,base,B,rR,Bin,?_,?_⟩
  · intro i s hs
    exact (inner i).2.2.2.2 s ((bd i).trans_le hs)
  · intro i
    rw [←Es,Bin i 0,←original_log_row_image (e i) (-Real.log (t i)) _ ((bd i).le.trans (le_add_of_nonneg_right (Nat.cast_nonneg 0))) (inner i).2.2.1]
    exact (far i).symm.mono (fun _ h=>h) (fun _ h=>h.1)

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.complete_cofinal_basis_from_the_same_true_outer_and_inner_log_products
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.the_original_far_labels_fix_the_distinguished_end_of_two_cofinal_books_without_identifying_depths
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.the_same_counted_original_material_roster_and_selected_ADM_labels_own_one_intrinsic_cofinal_end_basis
