import C30RSeatSpin.OriginalPhysicalTheSameCountedEndsAndIntrinsicCutoffsPayTheOldPhysicalObserverSignedChargesAndAllCofinalTailsR3
import C30RTod5TheCofinalPhysicalEndReplacementKeepsTheSameOriginalOrbitCoreAndNativeClockWindows

/-! Give the old maximal graph its actual compact cut directly from the
one normalized original clock book. The real harmonic Cartesian reader
only loses its shallow points, and the old inner cutoffs keep the
physical normalized depth and their genuine open domains. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Topology Tod4 RestHarmonic SpinClifford SpinEnd
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500

theorem the_same_original_adm_cartesian_writer_can_start_at_any_true_further_radius_without_changing_its_physical_points_or_derivatives
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
    (k : OpenPartialHomeomorph Q SpaceModel) (r b : ℝ) (rb : r≤b)
    (kt : k.target={y|r<‖y‖})
    (ks : ContMDiffOn CutModel NativeSpaceModel ∞ k k.source)
    (ki : ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target) :
    ∃ e : OpenPartialHomeomorph Q SpaceModel,
      e.source={q|q∈k.source ∧ b<‖k q‖} ∧ e.target={y|b<‖y‖} ∧
      (∀q,e q=k q) ∧ (∀y,e.symm y=k.symm y) ∧
      ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target := by
  let V : Set SpaceModel := {y|b<‖y‖}
  let W := k.symm.restrOpen V (isOpen_lt continuous_const continuous_norm)
  let e := W.symm
  have es : e.source={q|q∈k.source ∧ b<‖k q‖} := rfl
  have sub : V⊆k.target := by
    rw [kt]
    exact fun _ y=>rb.trans_lt y
  have et : e.target=V := inter_eq_right.mpr sub
  refine ⟨e,es,et,fun _=>rfl,fun _=>rfl,?_,?_⟩
  · change ContMDiffOn CutModel NativeSpaceModel ∞ k e.source
    rw [es]
    exact ks.mono (fun _ h=>h.1)
  · change ContMDiffOn NativeSpaceModel CutModel ∞ k.symm e.target
    rw [et]
    exact ki.mono sub

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

/-- No compact-core hypothesis is imposed in addition to the original
matched book. Its already disjoint true rooms supply both the arbitrary
late closed cores and the literal outer exclusion for the same old ADM
observer. The inner energy inputs refer only to the same old sections. -/
theorem the_old_maximal_graph_and_its_native_matched_log_book_auto_register_the_intrinsic_cutoffs_and_every_late_compact_core_on_their_own_adm_end
    (D : RestActualOriginalPhysicalEndReceipt H τ) {u : Q→ℝ}
    {e : OpenPartialHomeomorph Q SpaceModel} (Ka : RestMassActualOneGraphNativeADMBook H τ D u e)
    {I : Type*} [Fintype I] (C : ActualGraphNativeLogClockCollars Q (Option I))
    (P : I→RestMassActualEscapingCollar Ka.atlas) (base : I→ℝ)
    (pSource : ∀i,(P i).U=(C.above (some i) (base i):Set Q))
    (pDepth : ∀i,(P i).σ=C.depth (some i))
    (pDeep : ∀i,∀d:ℝ,∃q∈(P i).U,d≤(P i).σ q)
    (b : ℝ) (bp : 0<b) (et : e.target={y|b<‖y‖})
    (outer : (C.room none:Set Q)=e.source)
    (outerDepth : ∀q∈e.source,C.depth none q=Real.log ‖e q‖)
    (pay : letI : MeasurableSpace Q := borel _
      letI : BorelSpace Q := ⟨rfl⟩
      letI : Nonempty Q := ⟨Ka.p⟩
      letI : SecondCountableTopology Q := H.actualOutsideOrbitSecondCountable
      ∀i,RestMassActualOriginalInnerCutoffPrice (P i) Ka.N) :
    ∃ E : RestMassActualCountedPhysicalGraphEndsWithIntrinsicCutoffs Ka I, E.P=P := by
  classical
  have inRoom (i : I) : (P i).U⊆(C.room (some i):Set Q) := by
    rw [pSource i]
    exact fun _ h=>h.1
  have outerOpen (r : ℝ) : IsOpen {q|q∈e.source ∧ r<‖e q‖} :=
    e.continuousOn.norm.isOpen_inter_preimage e.open_source isOpen_Ioi
  have innerOpen (i : I) (d : ℝ) : IsOpen {q|q∈(P i).U ∧ d<(P i).σ q} := by
    have cd : ContinuousOn (P i).σ (P i).U := by
      rw [pDepth i]
      exact (C.continuousDepth (some i)).mono (inRoom i)
    exact cd.isOpen_inter_preimage (P i).openU isOpen_Ioi
  have late (r : ℝ) (d : I→ℝ) :
      IsCompact {q|¬(q∈e.source ∧ r<‖e q‖) ∧ ∀i,¬(q∈(P i).U ∧ d i<(P i).σ q)} := by
    let U : Set Q := {q|q∈e.source ∧ r<‖e q‖} ∪ ⋃i,{q|q∈(P i).U ∧ d i<(P i).σ q}
    have eq : {q|¬(q∈e.source ∧ r<‖e q‖) ∧ ∀i,¬(q∈(P i).U ∧ d i<(P i).σ q)}=Uᶜ := by
      ext q
      constructor
      · rintro ⟨h,h'⟩ (hq|hq)
        · exact h hq
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hq
          exact h' i hi
      · intro h
        exact ⟨fun hq=>h (Or.inl hq),fun i hq=>h (Or.inr (mem_iUnion.mpr ⟨i,hq⟩))⟩
    rw [eq]
    have uOpen : IsOpen U := (outerOpen r).union (isOpen_iUnion (fun i=>innerOpen i (d i)))
    let R := max r 1
    have Rp : 0<R := zero_lt_one.trans_le (le_max_right _ _)
    let t : Option I→ℝ
      | none=>max (C.start none) (Real.log R)
      | some i=>max (C.start (some i)) (max (base i) (d i))
    have dl (j:Option I) : C.start j≤t j := by
      cases j <;> exact le_max_left _ _
    refine (c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C t dl).of_isClosed_subset uOpen.isClosed_compl ?_
    intro q hq hu
    apply hq
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    cases j with
    | none =>
      have qe : q∈e.source := by
        rw [←outer]
        exact hj.1
      have kp : 0<‖e q‖ := by
        have Ht := e.map_source qe
        rw [et] at Ht
        exact bp.trans Ht
      have qt : t none<C.depth none q := hj.2
      rw [outerDepth q qe] at qt
      have lR : Real.log R<Real.log ‖e q‖ := (le_max_right (C.start none) _).trans_lt qt
      exact Or.inl ⟨qe,(le_max_left r 1).trans_lt ((Real.log_lt_log_iff Rp kp).mp lR)⟩
    | some i =>
      have qb : base i<C.depth (some i) q :=
        ((le_max_left (base i) (d i)).trans (le_max_right (C.start (some i)) _)).trans_lt hj.2
      have qt : d i<C.depth (some i) q :=
        ((le_max_right (base i) (d i)).trans (le_max_right (C.start (some i)) _)).trans_lt hj.2
      exact Or.inr (mem_iUnion.mpr ⟨i,⟨by rw [pSource i];exact ⟨hj.1,qb⟩,
        by rw [pDepth i];exact qt⟩⟩)
  refine ⟨{
    P := P
    pay := pay
    separate := fun i j ne=>(C.separate (some i) (some j) (fun h=>ne (Option.some.inj h))).mono (inRoom i) (inRoom j)
    outsideDisjoint := ?_
    deep := pDeep
    compactCore := ?_ },rfl⟩
  · intro i
    rw [Ka.chartEq]
    apply (C.separate none (some i) (by simp)).mono
    · intro q hq
      rw [outer]
      exact hq.1
    · exact inRoom i
  · intro r _ d _
    rw [Ka.chartEq]
    exact late r d

#print axioms the_same_original_adm_cartesian_writer_can_start_at_any_true_further_radius_without_changing_its_physical_points_or_derivatives
#print axioms the_old_maximal_graph_and_its_native_matched_log_book_auto_register_the_intrinsic_cutoffs_and_every_late_compact_core_on_their_own_adm_end
end
end EMClassification.Tod3.Recovery
