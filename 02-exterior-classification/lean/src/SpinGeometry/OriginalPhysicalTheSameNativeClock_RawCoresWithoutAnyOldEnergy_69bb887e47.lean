import C30RSeatSpin.OriginalPhysicalTheSameMatchedOriginalClockPaysItsOwnBoundaryHomologyAndEveryMarkedOldCutoffAndRawSphere
import C30RSeatSpin.OriginalPhysicalTheSameCountedLogEndProductsPayEveryRealTruncationAndAllTheirOwnForwardTailsWithoutAnOldCutoffBookR2

/-! Extract the geometric portion of the same counted physical roster
without asking for cutoff energies of the old graph. The configured
Cartesian AF reader and the literal raw material spheres exhaust the
same real compact remainders, even if the realized normalized inner
depths and raw material depths are different functions. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford C30RSeatEnds
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_original_normalized_clock_and_its_literal_raw_spherical_writers_supply_compact_forward_cores_in_the_actual_ADM_cartesian_chart
    (R:OriginalC30RSignedDegreeSection H)
    (material:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (C:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (A:ActualSpatialMetricAtlas Q)
    (W:∀i:edgeComponents R.sectionSet,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (material i) C A)
    (k:OpenPartialHomeomorph Q SpaceModel)
    (outer:∀q∈(C.room none:Set Q),q∈k.source ∧ 0<‖k q‖ ∧ C.depth none q=Real.log ‖k q‖)
    {n:ℕ} (mark:Fin n≃edgeComponents R.sectionSet) :
    let I := fun i:Fin n=>(W (mark i)).I
    let T : Option (Fin n)→ℕ→Set Q := fun
      | none,j=>{q | q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
      | some i,j=>{q | q∈(I i).source ∧ (j:ℝ)<((I i) q).1}
    Pairwise (fun i j=>Disjoint (I i).source (I j).source) ∧
    ∀ j:ℕ,IsCompact (⋃ i,T i j)ᶜ := by
  classical
  intro I T
  let E := edgeComponents R.sectionSet
  letI : Finite E :=
    (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).1.to_subtype
  have ir (i:E) : (W i).I.source⊆(C.room (some i):Set Q) := by
    intro q hq
    have a := (W i).same hq
    rw [(W i).room] at a
    exact a.1
  have sep : Pairwise (fun i j=>Disjoint (I i).source (I j).source) := by
    intro i j ne
    have diff : some (mark i)≠some (mark j) := fun h=>ne (mark.injective (Option.some.inj h))
    exact (C.separate _ _ diff).mono (ir (mark i)) (ir (mark j))
  refine ⟨sep,?_⟩
  intro j
  choose n₀ fit using (fun i:E=>(W i).cofinal ((j:ℝ)+1))
  let cut : Option E→ℝ := fun
    | none=>max (C.start none) (j:ℝ)
    | some i=>max (C.start (some i))
      (max (W i).floor ((W i).P.base+(n₀ i:ℝ)))
  have after (i:Option E) : C.start i≤cut i := by
    cases i <;> exact le_max_left _ _
  have compact :=
    c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C cut after
  have top (i:Option (Fin n)) : IsOpen (T i j) := by
    cases i with
    | none =>
      exact k.continuousOn.norm.isOpen_inter_preimage k.open_source isOpen_Ioi
    | some i =>
      exact (I i).continuousOn.fst.isOpen_inter_preimage (I i).open_source isOpen_Ioi
  apply compact.of_isClosed_subset (isOpen_iUnion top).isClosed_compl
  intro q hq h
  apply hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  cases i with
  | none =>
    obtain ⟨ks,kp,read⟩ := outer q hi.1
    have lt₀ : (j:ℝ)<C.depth none q := (le_max_right _ _).trans_lt hi.2
    have lt₁ : (j:ℝ)<Real.log ‖k q‖ := read ▸ lt₀
    have exp := Real.exp_lt_exp.mpr lt₁
    rw [Real.exp_log kp] at exp
    exact mem_iUnion.mpr ⟨none,ks,exp⟩
  | some i =>
    let w := W i
    have d : max w.floor (w.P.base+(n₀ i:ℝ))<C.depth (some i) q :=
      (le_max_right _ _).trans_lt hi.2
    have p : q∈w.P.U := by
      rw [w.room]
      exact ⟨hi.1,(le_max_left _ _).trans_lt d⟩
    have native : q∈knActualTrueOpenPhysicalInnerTail w.P (n₀ i) := by
      change q∈w.P.U ∧ w.P.base+(n₀ i:ℝ)<w.P.σ q
      rw [w.depth]
      exact ⟨p,(le_max_right _ _).trans_lt d⟩
    have paid := fit i q native
    let l := mark.symm i
    have jl : mark l=i := mark.apply_symm_apply i
    have il : I l=w.I := congrArg (fun z=>(W z).I) jl
    have hx : q∈(I l).source := by
      rw [il]
      exact paid.1
    have ld : (j:ℝ)<(I l q).1 := by
      rw [il]
      exact (lt_add_one _).trans_le ((le_max_right _ _).trans paid.2)
    exact mem_iUnion.mpr ⟨some l,hx,ld⟩

#print axioms the_same_original_normalized_clock_and_its_literal_raw_spherical_writers_supply_compact_forward_cores_in_the_actual_ADM_cartesian_chart
end
end EMClassification.Tod3.Recovery
