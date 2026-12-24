import C30RSeatSpin.OriginalPhysicalTheSameMatchedOriginalClockPaysItsOwnBoundaryHomologyAndEveryMarkedOldCutoffAndRawSphere
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedClockAndItsLiteralADMChartPayTheEntireOldClosedCoreForIntrinsicMass

/-! A single actual old section has two uses for the same finite labels.
Its own normalized smooth depths carry the intrinsic lapse-cutoff
energy. The original zero-time material coordinates identify each
inner sphere required in the final static recognition. The clock
book pays all genuine compact remainders before the new Gauss/Dirac
argument begins. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Topology Tod4 RestHarmonic SpinClifford SpinEnd C30RSeatEnds
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 10000000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

/-- The exact forward branch data of the original old maximal graph.
The counted material witness is the same one used by the normalized
stationary clock, and none of the angle or radius maps is supplied as
an unrelated asymptotic chart. -/
theorem the_same_native_form_of_the_actual_old_maximal_graph_and_its_fixed_marked_clock_roster_supply_every_original_inner_identification_and_the_positive_mass_needed_by_the_two_forward_branches
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    {u : Q→ℝ} {e : OpenPartialHomeomorph Q SpaceModel}
    (Ka : RestMassActualOneGraphNativeADMBook H τ D u e) (tag : Ka.hasNativeWindows)
    (cut : ∀y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (R : OriginalC30RSignedDegreeSection H) {k : ℕ} (mark : Fin k≃edgeComponents R.sectionSet)
    (material : ∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (C : ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (W : ∀i:edgeComponents R.sectionSet,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (material i) C Ka.atlas)
    (b : ℝ) (bp : 0<b) (et : e.target={y|b<‖y‖})
    (outer : (C.room none:Set Q)=e.source)
    (outerDepth : ∀q∈e.source,C.depth none q=Real.log ‖e q‖)
    (pay : letI : MeasurableSpace Q := borel _
      letI : BorelSpace Q := ⟨rfl⟩
      letI : Nonempty Q := ⟨Ka.p⟩
      letI : SecondCountableTopology Q := H.actualOutsideOrbitSecondCountable
      ∀i,RestMassActualOriginalInnerCutoffPrice (W i).P Ka.N) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u →
    ∃ E : RestMassActualCountedPhysicalGraphEndsWithIntrinsicCutoffs Ka (Fin k),
      (∀i,E.P i=(W (mark i)).P) ∧
      (∀i,((W (mark i)).I).source⊆(E.P i).U) ∧
      (∀i,∃n:ℕ,∀q∈knActualTrueOpenPhysicalInnerTail (E.P i) n,
        q∈((W (mark i)).I).source ∧ (W (mark i)).start≤((W (mark i)).I q).1) ∧
      (∀i s,(W (mark i)).lo<s→∀y:ActualEndUnitSphere,
        ∃r:↥(Ioo (0:ℝ) (material (mark i)).a),r.val=Real.exp (-s) ∧
          (W (mark i)).I.symm (s,y)=(material (mark i)).b (r,(W (mark i)).angle y)) ∧
      Nonempty (Fin k) ∧ 0<D.sameADMMass ∧ (∀q,0<Ka.N q ∧ Ka.N q<1) := by
  classical
  let I := edgeComponents R.sectionSet
  letI : Finite I :=
    (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).1.to_subtype
  letI : Fintype I := Fintype.ofFinite I
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro uc
  obtain ⟨E₀,Ew⟩ :=
    the_old_maximal_graph_and_its_native_matched_log_book_auto_register_the_intrinsic_cutoffs_and_every_late_compact_core_on_their_own_adm_end
      D Ka C (fun i=>(W i).P) (fun i=>(W i).floor) (fun i=>(W i).room) (fun i=>(W i).depth)
      (fun i=>(W i).deep) b bp et outer outerDepth pay
  let P (i:Fin k) := E₀.P (mark i)
  have Pread(i:Fin k) : P i=(W (mark i)).P := congrFun Ew (mark i)
  let E : RestMassActualCountedPhysicalGraphEndsWithIntrinsicCutoffs Ka (Fin k) := {
    P := P
    pay := fun i=>E₀.pay (mark i)
    separate := fun i j ne=>E₀.separate (show mark i≠mark j from fun h=>ne (mark.injective h))
    outsideDisjoint := fun i=>E₀.outsideDisjoint (mark i)
    deep := fun i=>E₀.deep (mark i)
    compactCore := by
      intro r rr d dd
      let a (j:I) := d (mark.symm j)
      have late (j:I) : (E₀.P j).base≤a j := by
        simpa only [P,a,mark.apply_symm_apply] using dd (mark.symm j)
      have core := E₀.compactCore r rr a late
      convert core using 1
      ext q
      constructor
      · rintro ⟨far,inside⟩
        refine ⟨far,fun j=>?_⟩
        simpa only [P,a,mark.apply_symm_apply] using inside (mark.symm j)
      · rintro ⟨far,inside⟩
        refine ⟨far,fun i=>?_⟩
        simpa only [P,a,mark.symm_apply_apply] using inside (mark i) }
  have p₀(i:Fin k) : E.P i=(W (mark i)).P := Pread i
  have non := RestMassActualOneGraphNativeADMBook.counted_physical_ends_nonempty_with_their_same_intrinsic_cutoff_core
    Ka tag cut E uc
  letI : Nonempty (Fin k) := non
  obtain ⟨_,_,mass,lapse⟩ :=
    Ka.mass_positive_from_its_real_inner_cutoff_energies_and_actual_closed_compact_remainders
      E.P E.pay E.separate E.outsideDisjoint E.deep E.compactCore
  refine ⟨E,p₀,?_,?_,fun i=>(W (mark i)).material,non,mass,lapse⟩
  · intro i
    rw [p₀ i]
    exact (W (mark i)).same
  · intro i
    rw [p₀ i]
    obtain ⟨n,fit⟩ := (W (mark i)).cofinal (W (mark i)).start
    exact ⟨n,fun q h=>⟨(fit q h).1,(le_max_left _ _).trans (fit q h).2⟩⟩

#print axioms the_same_native_form_of_the_actual_old_maximal_graph_and_its_fixed_marked_clock_roster_supply_every_original_inner_identification_and_the_positive_mass_needed_by_the_two_forward_branches
end
end EMClassification.Tod3.Recovery
