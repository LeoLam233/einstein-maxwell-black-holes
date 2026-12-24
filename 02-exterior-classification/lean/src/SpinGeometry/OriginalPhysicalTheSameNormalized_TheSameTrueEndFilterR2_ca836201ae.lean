import C30RSeatSpin.OriginalPhysicalTheSameCountedLogarithmicEndIsTheOldNativeEscapingCollarAndItsExactPhysicalSphereWriterR2
import TOD2_C30R_ACTUAL_THE_REAL_PRODUCT_ITSELF_PAYS_CONNECTED_COMPACT_ESCAPE_AND_ONE_DEEP_MATCHED_SEQUENCE_FIXES_ITS_LABEL_M475
import C30RTod5TheCofinalPhysicalEndReplacementKeepsTheSameOriginalOrbitCoreAndNativeClockWindows

/-! The logarithmic depth used to differentiate the cutoff belongs to
the normalized smooth room. The sphere used to identify the physical
model belongs to the old counted writer. Both end filters are those of
the same original mark even when their depths are different. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Topology Tod4 RestHarmonic SpinClifford SpinEnd
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500

private theorem trim_true_log_without_changing_the_writer
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Q (ℝ×Y)) (a b : ℝ)
    (target : e.target=Ioi a×ˢ(univ:Set Y)) (ab : a≤b) :
    ∃ U : OpenPartialHomeomorph Q (ℝ×Y),
      U.source={q|q∈e.source ∧ b<(e q).1} ∧ U.target=Ioi b×ˢ(univ:Set Y) ∧
      (∀q,U q=e q) ∧ (∀z,U.symm z=e.symm z) := by
  let U := (e.symm.restrOpen (Ioi b×ˢ(univ:Set Y)) (isOpen_Ioi.prod isOpen_univ)).symm
  refine ⟨U,?_,?_,fun _=>rfl,fun _=>rfl⟩
  · ext q
    change (q∈e.source ∧ (e q).1∈Ioi b ∧ (e q).2∈(univ:Set Y)) ↔ _
    simp only [mem_Ioi,mem_univ,and_true,mem_setOf_eq]
  · ext z
    change (z∈e.target ∧ z∈Ioi b×ˢ(univ:Set Y)) ↔ _
    rw [target]
    exact ⟨And.right,fun h=>⟨⟨ab.trans_lt h.1,h.2⟩,h⟩⟩

private theorem true_late_log_depth_escapes_a_fixed_compact_in_its_own_source
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y] [PreconnectedSpace Y]
    (e : OpenPartialHomeomorph Q (ℝ×Y)) (a b : ℝ) (ab : a<b)
    (target : e.target=Ioi a×ˢ(univ:Set Y))
    (closed : IsClosed {q|q∈e.source ∧ b≤(e q).1}) (K : Set Q) (kc : IsCompact K) :
    ∃ d≥b,∀q, q∈e.source → d<(e q).1 → q∉K := by
  obtain ⟨d,db,separate⟩ :=
    (kn_actual_the_true_original_open_product_its_single_closed_deep_tail_and_connected_angles_produce_all_later_connected_escapes
      e a b ab target closed).2 K kc
  refine ⟨d,db,?_⟩
  intro q hq hdeep hK
  exact (Set.disjoint_left.mp separate) ⟨e q,⟨hdeep,mem_univ _⟩,e.left_inv hq⟩ hK

/-- Keep the one old spatial metric atlas, the genuinely normalized
smooth depth and the actual old material sphere reader. Only shorten
the two open rooms at true depths; neither event writer is replaced. -/
theorem the_same_normalized_smooth_cutoff_depth_and_the_original_material_sphere_read_exactly_one_counted_end_without_identifying_their_radius_functions
    {Q Y J : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q] [TopologicalSpace Y]
    [CompactSpace Y] [Nonempty Y] [PreconnectedSpace Y] [Finite J]
    (A : ActualSpatialMetricAtlas Q)
    (ai : ∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (C : ActualGraphNativeLogClockCollars Q J) (i : J)
    (raw norm : OpenPartialHomeomorph Q (ℝ×Y)) (a c b : ℝ)
    (rt : raw.target=Ioi a×ˢ(univ:Set Y)) (nt : norm.target=Ioi c×ˢ(univ:Set Y))
    (cb : c<b) (rs : (C.room i:Set Q)=raw.source) (rd : C.depth i=(fun q=>(raw q).1))
    (inc : norm.source⊆raw.source)
    (closed : ∀d≥b,IsClosed (norm.symm '' (Ici d×ˢ(univ:Set Y))))
    (cofinal : ∃d≥C.start i,(C.above i d:Set Q)⊆norm.symm '' (Ioi b×ˢ(univ:Set Y)))
    (smooth : ContMDiffOn CutModel RModel ∞ (fun q=>(norm q).1) norm.source)
    (sphere : Y≃ₜactualTopologicalAngularStandardSphere) :
    ∃ (P : RestMassActualEscapingCollar A) (angle : ActualEndUnitSphere≃ₜY)
      (I : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere)) (l start : ℝ),
      P.U={q|q∈norm.source ∧ b+1<(norm q).1} ∧ (∀q,P.σ q=(norm q).1) ∧
      P.base=b+1+2 ∧ (∀d:ℝ,∃q∈P.U,d≤P.σ q) ∧
      a<l ∧ l<start ∧ I.target=Ioi l×ˢ(univ:Set ActualEndUnitSphere) ∧
      I.source={q|q∈raw.source ∧ l<(raw q).1} ∧ I.source⊆P.U ∧
      (∀s y,I.symm (s,y)=raw.symm (s,angle y)) ∧
      IsClosed {q|q∈I.source ∧ start≤(I q).1} ∧
      ∀d:ℝ,∃n:ℕ,∀q∈knActualTrueOpenPhysicalInnerTail P n,q∈I.source ∧ max start d≤(I q).1 := by
  classical
  have rawClosed (d : ℝ) (hd : C.start i≤d) :
      IsClosed {q|q∈raw.source ∧ d≤(raw q).1} := by
    have h := C.closedHigh i d hd
    rw [rs,rd] at h
    exact h
  have normClosed (d : ℝ) (hd : b≤d) :
      IsClosed {q|q∈norm.source ∧ d≤(norm q).1} := by
    have eq := c30rTod5_a_late_real_end_slice_is_exactly_the_image_in_its_own_inverse
      norm (Ici d) (by
        rw [nt]
        exact fun _ h=>⟨cb.trans_le (hd.trans h.1),h.2⟩)
    change IsClosed (norm.source∩(fun q=>(norm q).1) ⁻¹' Ici d)
    rw [eq]
    exact closed d hd
  have lateNorm : c<b+1 := cb.trans (lt_add_one _)
  obtain ⟨E,Es,Et,Ef,_⟩ := trim_true_log_without_changing_the_writer norm c (b+1) nt lateNorm.le
  have closedE (d : ℝ) (hd : b+1<d) : IsClosed {q|q∈E.source ∧ d≤(E q).1} := by
    have eq : {q|q∈E.source ∧ d≤(E q).1}={q|q∈norm.source ∧ d≤(norm q).1} := by
      ext q
      simp only [mem_setOf_eq,Es,Ef]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hd.trans_le h.2⟩,h.2⟩⟩
    rw [eq]
    exact normClosed d ((lt_add_one b).trans hd).le
  have smoothE : ContMDiffOn CutModel RModel ∞ (fun q=>(E q).1) E.source := by
    have eq : (fun q=>(E q).1)=(fun q=>(norm q).1) := funext (fun q=>congrArg Prod.fst (Ef q))
    rw [eq,Es]
    exact smooth.mono (fun _ h=>h.1)
  obtain ⟨P,_,_,Pu,Pf,Pb,_,_,_,_,pd,_,_⟩ :=
    the_original_counted_smooth_log_product_makes_its_own_old_escaping_collar_and_Euclidean_spherical_writer_with_no_extra_label_matching_premise
      A ai E (b+1) Et closedE smoothE sphere
  have pSrc : P.U={q|q∈norm.source ∧ b+1<(norm q).1} := Pu.trans Es
  have pDepth (q : Q) : P.σ q=(norm q).1 := (Pf q).trans (congrArg Prod.fst (Ef q))
  obtain ⟨d,_,enter⟩ := cofinal
  let Jc : Set (ℝ×Y) := Icc b (b+1)×ˢuniv
  have Jct : Jc⊆norm.target := by
    rw [nt]
    exact fun _ h=>⟨cb.trans_le h.1.1,h.2⟩
  have Jcc : IsCompact (norm.symm '' Jc) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (norm.continuousOn_symm.mono Jct)
  let ar := max (C.start i) (a+1)
  have ar0 : C.start i≤ar := le_max_left _ _
  have arA : a<ar := (lt_add_one a).trans_le (le_max_right _ _)
  obtain ⟨d',da,avoid⟩ := true_late_log_depth_escapes_a_fixed_compact_in_its_own_source
    raw a ar arA rt (rawClosed ar ar0) _ Jcc
  let l := max d d'
  let start := l+1
  have al : a<l := arA.trans_le (da.trans (le_max_right _ _))
  have ls : l<start := lt_add_one _
  have ls₀ : C.start i≤start := ar0.trans (da.trans ((le_max_right d d').trans ls.le))
  obtain ⟨U,Us,Ut,Uf,Ui⟩ := trim_true_log_without_changing_the_writer raw a l rt al.le
  have into (q : Q) (hq : q∈U.source) : q∈P.U := by
    rw [Us] at hq
    have old : q∈C.above i d := by
      change q∈(C.room i:Set Q) ∧ d<C.depth i q
      rw [rs,rd]
      exact ⟨hq.1,(le_max_left d d').trans_lt hq.2⟩
    obtain ⟨z,zpos,rfl⟩ := enter old
    have zt : z∈norm.target := by
      rw [nt]
      exact ⟨cb.trans zpos.1,zpos.2⟩
    rw [pSrc]
    refine ⟨norm.map_target zt,?_⟩
    rw [norm.right_inv zt]
    by_contra! near
    exact (avoid _ hq.1 ((le_max_right d d').trans_lt hq.2))
      ⟨z,⟨⟨zpos.1.le,near⟩,mem_univ _⟩,rfl⟩
  obtain ⟨v,I,Is,It,If,Ii,_⟩ :=
    the_same_counted_inner_angle_has_its_own_physical_sphere_reader_with_no_change_to_any_original_log_depth_event_or_open_or_closed_cut U l Ut sphere
  have Iread (q : Q) : (I q).1=(raw q).1 := (If q).1.trans (congrArg Prod.fst (Uf q))
  have Iinv (s : ℝ) (y : ActualEndUnitSphere) : I.symm (s,y)=raw.symm (s,v.symm y) := by
    simpa only [v.apply_symm_apply] using (Ii s (v.symm y)).trans (Ui (s,v.symm y))
  refine ⟨P,v.symm,I,l,start,pSrc,pDepth,Pb,pd,al,ls,It,Is.trans Us,?_,Iinv,?_,?_⟩
  · intro q h
    exact into q (Is ▸ h)
  · have eq : {q|q∈I.source ∧ start≤(I q).1}={q|q∈raw.source ∧ start≤(raw q).1} := by
      ext q
      simp only [mem_setOf_eq,Is,Us,Iread]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,ls.trans_le h.2⟩,h.2⟩⟩
    rw [eq]
    exact rawClosed start ls₀
  · intro d₁
    let h := max start d₁
    let cut : J→ℝ := fun j=>if j=i then h else C.start j
    have after (j : J) : C.start j≤cut j := by
      by_cases jE:j=i
      · subst j
        simpa only [cut,if_pos rfl] using ls₀.trans (le_max_left start d₁)
      · simp [cut,jE]
    let K : Set Q := (⋃ j,(C.above j (cut j):Set Q))ᶜ
    have kc : IsCompact K := c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C cut after
    obtain ⟨T,Tb,noK⟩ := true_late_log_depth_escapes_a_fixed_compact_in_its_own_source
      norm c b cb nt (normClosed b le_rfl) K kc
    obtain ⟨n,nT⟩ := exists_nat_gt (T-P.base)
    refine ⟨n,?_⟩
    intro q qn
    change q∈P.U ∧ P.base+(n:ℝ)<P.σ q at qn
    have qr : q∈norm.source := by
      have hq := qn.1
      rw [pSrc] at hq
      exact hq.1
    have qT : T<(norm q).1 := by linarith only [nT,qn.2,pDepth q]
    have qOld : q∈(C.room i:Set Q) := by
      rw [rs]
      exact inc qr
    have qu : q∈⋃ j,(C.above j (cut j):Set Q) := by
      have nam := noK q qr qT
      change ¬ q∉⋃ j,(C.above j (cut j):Set Q) at nam
      exact not_not.mp nam
    obtain ⟨j,jq⟩ := mem_iUnion.mp qu
    have eq : j=i := by
      by_contra ne
      exact Set.disjoint_left.mp (C.separate j i ne) jq.1 qOld
    subst j
    have read : h<(raw q).1 := by
      simpa only [cut,if_pos rfl,rd] using (show cut i<C.depth i q from jq.2)
    have qi : q∈I.source := by
      rw [Is,Us]
      exact ⟨inc qr,(ls.trans_le (le_max_left start d₁)).trans read⟩
    exact ⟨qi,by rw [Iread]; exact read.le⟩

#print axioms the_same_normalized_smooth_cutoff_depth_and_the_original_material_sphere_read_exactly_one_counted_end_without_identifying_their_radius_functions
end
end EMClassification.Tod3.Recovery
