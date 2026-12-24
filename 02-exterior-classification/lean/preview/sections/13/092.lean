import C30RSeatSpin.OriginalPhysicalTheSameMeasuredOldLapseAndItsOriginalCountedEndTracesPayTheWholeOriginalProjectiveGap
import integration_tod3.RestActualNativeADMBookExcludesZeroEnds
import TOD2_C30R_ACTUAL_THE_ORIGINAL_MAXIMAL_GRAPH_ADM_BOOK_PUSHES_ITS_OWN_TRUE_UNIT_NORMAL_AND_MEASURED_LAPSE_BACK_TO_THE_SAME_PHYSICAL_SECTION_WITH_ALL_THREE_ANGULAR_AND_RADIAL_COLUMNS_M387_R2
import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86
import C30RSeatSpin.OriginalPhysicalTheSameOldJacobiMassBookAndChosenFutureNormalPayTheStrictOriginalDOCGapForTheActualDeformation

/-! On the same ADM product chosen for the original old graph, the
genuine cofinal end topology pays existence of an inner label. Its
measured inner traces then open the projective window with the unit
normal already supplied by the old maximal foliation. -/
namespace EMClassification.Tod4
open Set Filter Metric Function Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem c30rTod5_one_actual_old_native_ADM_graph_and_its_cofinal_original_ends_supply_the_old_unit_observer_and_all_true_positive_ernst_denominators_before_the_deformation
    (D : RestActualOriginalPhysicalEndReceipt H τ) (a1 : D.a=1) {u : Q→ℝ}
    {k : OpenPartialHomeomorph Q SpaceModel} (K : RestMassActualOneGraphNativeADMBook H τ D u k)
    (tag : K.hasNativeWindows)
    (cut : ∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    {I : Type*} [Fintype I] {A : I→Type*} [∀i,TopologicalSpace (A i)] (non : ∀i,Nonempty (A i))
    (J : ∀i,OpenPartialHomeomorph Q (ℝ×A i)) (d : I→ℝ)
    (target : ∀i,(J i).target=Ioi (d i) ×ˢ (univ : Set (A i))) :
    let T : Option I→ℕ→Set Q := fun
      | none,n=>{q | q∈k.source ∧ Real.exp (n:ℝ)<‖k q‖}
      | some i,n=>{q | q∈(J i).source ∧ (n:ℝ)<((J i) q).1}
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let σ : Q→H.actualOutsideOpen := fun q=>D.product (u q,q)
    ContMDiff CutModel RModel ∞ u →
    (∀ᶠ n in atTop,IsCompact (⋃ i,T i n)ᶜ) →
    (∀(i:I) (ε:ℝ),0<ε→∃c:ℝ,∀q∈(J i).source,c<((J i) q).1→K.N q<ε) →
    Nonempty I ∧
    (∀q,0<K.N q ∧ K.N q<1) ∧
    (∃ n:(q:Q)→TVec (σ q).val,
      (∀q,H.g (σ q).val (n q) (n q)= -1) ∧
      (∀q,-H.g (σ q).val (H.T (σ q).val) (n q)=K.N q) ∧
      ∀q i,H.g (σ q).val (n q)
        (mfderiv NativeSpaceModel STModel ((fun x=>(σ x).val) ∘ (K.atlas.chart q).symm)
          ((K.atlas.chart q) q) (endUnitAxis i))=0) ∧
    ∀ x∈H.outside,
      let f := c30rOriginalF H x
      let U : ℂ := (1-knActualRawPhysicalMarkedErnst H D x)/2
      f<1 ∧ 0<U.re ∧ (∀l∈Icc (0:ℝ) 1,0<1-l*f) ∧
        (∀s∈Icc (0:ℝ) 1,0<Complex.normSq ((s:ℂ)+(1-(s:ℂ))*U)) := by
  classical
  intro T
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro σ us late inner
  have inh : Nonempty I := by
    by_contra no
    obtain ⟨m,hm⟩ := eventually_atTop.1 late
    apply K.original_horizon_excludes_no_inner_ends tag cut ?_ us
    intro r rr
    let R := max r 1
    obtain ⟨n,hn⟩ := exists_nat_gt (Real.log R)
    let j := max n m
    have jn : (n:ℝ)≤(j:ℝ) := by exact_mod_cast (le_max_left n m)
    have logj : Real.log R<(j:ℝ) := hn.trans_le jn
    have Rp : 0<R := zero_lt_one.trans_le (le_max_right r 1)
    have ER : R<Real.exp (j:ℝ) := by
      have c := Real.exp_lt_exp.mpr logj
      rwa [Real.exp_log Rp] at c
    let e := K.atlas.chart K.p
    have eK : e=k := K.chartEq
    have openR : IsOpen {q:Q|q∈e.source ∧ r<‖e q‖} :=
      e.continuousOn.norm.isOpen_inter_preimage e.open_source isOpen_Ioi
    apply (hm j (le_max_right n m)).of_isClosed_subset openR.isClosed_compl
    intro q hq h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    cases i with
    | none =>
      change q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖ at hi
      rw [←eK] at hi
      exact hq ⟨hi.1,((le_max_left r 1).trans_lt ER).trans hi.2⟩
    | some i => exact no ⟨i⟩
  let i := Classical.choice inh
  let y := Classical.choice (non i)
  have strict :=
    the_same_original_old_ADM_and_inner_lapse_traces_on_the_genuine_counted_collar_roster_make_its_own_measured_lapse_strictly_between_zero_and_one
      D K J d target i y late inner
  obtain ⟨n,unit,lapse,orth⟩ :=
    kn_actual_the_registered_original_maximal_graphs_own_foliation_gives_a_physical_unit_normal_with_its_true_measured_Killing_lapse_and_annihilates_all_three_actual_spatial_columns_on_the_same_uncut_section
      H D K tag us
  have openLapse (q:Q) : -H.g (σ q).val (D.a⁻¹ • H.T (σ q).val) (n q) ∈ Ioo (0:ℝ) 1 := by
    rw [lapse q]
    exact strict q
  have pay :=
    kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC
      H D σ (fun q=>D.orbit (u q) q) n unit openLapse
  refine ⟨inh,strict,⟨n,unit,fun q=>?_,orth⟩,?_⟩
  · simpa only [a1,inv_one,one_smul] using lapse q
  · intro x hx
    obtain ⟨f,U,p,B⟩ := pay x hx
    have f1 : c30rOriginalF H x<1 := by
      simpa only [c30rOriginalF,a1,inv_one,one_pow,one_mul] using (sub_pos.mp f)
    refine ⟨f1,U,?_,B⟩
    simpa only [c30rOriginalF,a1,inv_one,one_pow,one_mul] using p

#print axioms c30rTod5_one_actual_old_native_ADM_graph_and_its_cofinal_original_ends_supply_the_old_unit_observer_and_all_true_positive_ernst_denominators_before_the_deformation
end
end EMClassification.Tod4
