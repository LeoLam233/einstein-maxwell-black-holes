import C30RSeatSpin.OriginalPhysicalTheSameUnitOldGraphOnlyNeedsItsNativeNormalizedInnerLapseTraceToStartTheWholeCanonicalDeformation

/-! The canonical deformation needs the actual old unit graph and its
true cofinal compact ends, not a second choice of raw angular sphere.
Use the very normalized receivers of the solved physical filling,
with their measured lapse trace, and the unchanged harmonic outer
tail. The raw physical sphere rechart is needed only later for the
classification, not for this old-lapse and positive mass argument. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
  Tod3.StationaryRicci Tod3.StationaryTransform Tod3.SpinClifford
open C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6700

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_actual_normalized_terminal_traces_of_the_same_solved_unit_old_graph_pay_positive_original_ADM_mass_and_the_true_canonical_deformation_without_a_raw_sphere_rechart
    (N : RestActualOriginalPhysicalEndReceipt H τ) (unit : N.a=1)
    {u : Q→ℝ} {k : OpenPartialHomeomorph Q SpaceModel}
    (Ka : RestMassActualOneGraphNativeADMBook H τ N u k) (tag : Ka.hasNativeWindows)
    (cut : ∀y∈k.target,(N.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ y))
    {I : Type*} [Fintype I] {Y : I→Type*} [∀i,TopologicalSpace (Y i)] (non : ∀i,Nonempty (Y i))
    (C : ActualGraphNativeLogClockCollars Q (Option I))
    (U : ∀i,OpenPartialHomeomorph Q (ℝ×Y i)) (lo : I→ℝ)
    (target : ∀i,(U i).target=Ioi (lo i) ×ˢ (univ : Set (Y i)))
    (inner : ∀i,(C.room (some i) : Set Q)=(U i).source ∧
      C.depth (some i)=(fun q=>(U i q).1))
    (outer : ∀q∈(C.room none : Set Q),q∈k.source ∧ 0<‖k q‖ ∧ C.depth none q=Real.log ‖k q‖)
    (trace : ∀i ε,0<ε→∃s:ℝ,∀q∈(U i).source,s<(U i q).1→|Ka.N q|<ε) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let σ := fun q=>N.product (u q,q)
    ContMDiff CutModel RModel ∞ u →
    0<N.sameADMMass ∧ Nonempty I ∧
    (∀q,0<Ka.N q ∧ Ka.N q<1) ∧
    (∃ z:(q:Q)→TVec (σ q).val,
      (∀q,H.g (σ q).val (z q) (z q)= -1) ∧
      (∀q,-H.g (σ q).val (H.T (σ q).val) (z q)=Ka.N q) ∧
      ∀q i,H.g (σ q).val (z q)
        (mfderiv NativeSpaceModel STModel ((fun x=>(σ x).val) ∘ (Ka.atlas.chart q).symm)
          ((Ka.atlas.chart q) q) (endUnitAxis i))=0) ∧
    ∀ x∈H.outside,
      let f:=c30rOriginalF H x
      let U₀:ℂ:=(1-knActualRawPhysicalMarkedErnst H N x)/2
      f<1 ∧ 0<U₀.re ∧ (∀l∈Icc (0:ℝ) 1,0<1-l*f) ∧
        (∀s∈Icc (0:ℝ) 1,0<Complex.normSq ((s:ℂ)+(1-(s:ℂ))*U₀)) := by
  classical
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro σ us
  let T : Option I→ℕ→Set Q := fun
    | none,j=>{q|q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
    | some i,j=>{q|q∈(U i).source ∧ (j:ℝ)<(U i q).1}
  have comp (j : ℕ) : IsCompact (⋃i,T i j)ᶜ := by
    let c (i : Option I) := max (C.start i) (j:ℝ)
    have after (i : Option I) : C.start i≤c i := le_max_left _ _
    have realCut :=
      c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C c after
    have openT (i : Option I) : IsOpen (T i j) := by
      cases i with
      | none => exact k.continuousOn.norm.isOpen_inter_preimage k.open_source isOpen_Ioi
      | some i => exact (U i).continuousOn.fst.isOpen_inter_preimage (U i).open_source isOpen_Ioi
    apply realCut.of_isClosed_subset (isOpen_iUnion openT).isClosed_compl
    intro q qr qh
    obtain ⟨i,hi⟩ := mem_iUnion.mp qh
    apply qr
    cases i with
    | none =>
      obtain ⟨ks,kpos,klog⟩ := outer q hi.1
      have wide : (j:ℝ)<Real.log ‖k q‖ := klog ▸ ((le_max_right (C.start none) (j:ℝ)).trans_lt hi.2)
      have radial := Real.exp_lt_exp.mpr wide
      rw [Real.exp_log kpos] at radial
      exact mem_iUnion.mpr ⟨none,ks,radial⟩
    | some i =>
      have usrc : q∈(U i).source := (inner i).1 ▸ hi.1
      have jside : (j:ℝ)<C.depth (some i) q := (le_max_right (C.start (some i)) (j:ℝ)).trans_lt hi.2
      rw [(inner i).2] at jside
      exact mem_iUnion.mpr ⟨some i,usrc,jside⟩
  have align (T₁ : Option I→ℕ→Set Q) (eq : ∀i j,T₁ i j=T i j) :
      ∀ᶠ j in atTop,IsCompact (⋃i,T₁ i j)ᶜ := by
    rw [show T₁=T from funext fun i=>funext (eq i)]
    exact Filter.Eventually.of_forall comp
  have small (i : I) (ε : ℝ) (ep : 0<ε) : ∃s:ℝ,∀q∈(U i).source,s<(U i q).1→Ka.N q<ε := by
    obtain ⟨s,h⟩ := trace i ε ep
    exact ⟨s,fun q hq hs=>lt_of_le_of_lt (le_abs_self _) (h q hq hs)⟩
  have base :=
    c30rTod5_one_actual_old_native_ADM_graph_and_its_cofinal_original_ends_supply_the_old_unit_observer_and_all_true_positive_ernst_denominators_before_the_deformation
      N unit Ka tag cut non U lo target us (by apply align; intro i j; cases i <;> rfl) small
  obtain ⟨i⟩ := base.1
  have mass :=
    (the_same_original_old_maximal_graph_pays_positive_ADM_mass_and_the_DOC_lapse_gap_from_its_actual_end_traces_without_an_inner_energy_price
      N Ka U lo target i (Classical.choice (non i)) (by apply align; intro i j; cases i <;> rfl) small).1
  exact ⟨mass,base⟩

#print axioms the_actual_normalized_terminal_traces_of_the_same_solved_unit_old_graph_pay_positive_original_ADM_mass_and_the_true_canonical_deformation_without_a_raw_sphere_rechart
end
end EMClassification.Tod4
