import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import C30RSeatSpin.OriginalPhysicalTheLiteralNativeLogEndRosterPaysEveryAngularCycleOnTheSameSlotOfItsActualCompactCut
import C30RSeatSpin.OriginalPhysicalTheActuallyDistinctEndBoundaryGeneratesItsOwnModTwoSecondClassesWithoutReplacingAnyAngularComponent

/-! The homology of the original cut does not need the later ADM clock
or either maximal graph. The physical stationary product retracts the
original DOC onto its own Q. On the same counted logarithmic collars
this supplies the actual compact pair and both of its homology rows:
each original angle has zero mod-two H1 and its own boundary represents
every absolute H2 class. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology Tod4 CategoryTheory Limits
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8800000

universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_bare_original_smooth_stationary_quotient_retracts_from_its_own_simply_connected_Doc_before_either_maximal_section
    (H : ClassificationInput (M:=M) (S:=S)) :
    SimplyConnectedSpace (OrbitSpace H.flow H.outside) := by
  let Q := OrbitSpace H.flow H.outside
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  letI : SimplyConnectedSpace H.actualOutsideOpen := H.actualOutside_simplyConnected
  obtain ⟨_,_,e,es,ex,_,_⟩:=H.actualSmoothAffineProduct
  let i : Q→H.actualOutsideOpen := fun q=>e.symm (0,q)
  let p : H.actualOutsideOpen→Q := fun x=>(e x).2
  have ic : Continuous i := ex.continuous.comp (continuous_const.prodMk continuous_id)
  have pc : Continuous p := continuous_snd.comp es.continuous
  exact actual_simply_connected_retract i p ic pc
    (fun q=>congrArg Prod.snd (e.apply_symm_apply (0,q)))

theorem the_same_original_finite_log_collar_family_already_pays_its_actual_cut_pair_and_all_its_unreplaced_angular_cycles
    (H : ClassificationInput (M:=M) (S:=S)) {I : Type*} [Finite I]
    {Y : I→Type u} [∀i,TopologicalSpace (Y i)]
    (E : ∀i,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Y i))
    (a d b : I→ℝ)
    (tar : ∀i,(E i).target=Ioi (a i) ×ˢ (univ : Set (Y i)))
    (ad : ∀i,a i≤d i) (db : ∀i,d i<b i)
    (closed : ∀i,∀h>d i,IsClosed {q|q∈(E i).source ∧ h≤(E i q).1})
    (sep : Pairwise (fun i j=>Disjoint (E i).source (E j).source))
    (compact : IsCompact (⋃i,originalNativeLogStrictDepth (E i) (b i))ᶜ) :
    let Q := OrbitSpace H.flow H.outside
    let C (i : I) : ActualTopologicalProductCollar Q (Y i) :=
      originalPhysicalLogCollarOfNativeChart (E i) (tar i) (ad i) (closed i)
    ∃ J : Finset I,(∀i,i∈J) ∧
      let K := originalDistinctAngularEndCut C b J
      let B := actualDistinctOriginalCutBoundary C b J
      K=(⋃i,originalNativeLogStrictDepth (E i) (b i))ᶜ ∧
      IsZero (originalRelativeSingularH2 B) ∧
      (∀ (i : I) (base : Y i) (z : NativeChain (Y i) 1), nativeDel1 (Y i) z=0→
        ∃ w : NativeChain (Y i) 2, nativeDel2 (Y i) w=z) ∧
      ∀ z : NativeChain K 2,nativeDel2 K z=0→
        ∃ (u : NativeChain B 2) (w : NativeChain K 3),
          nativeDel2 B u=0 ∧ z=nativeSubspacePush B 2 u+nativeDel3 K w := by
  classical
  intro Q C
  letI : T2Space Q := H.actualOutsideOrbitT2
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace (H:=SpaceModel) _
  letI : SimplyConnectedSpace Q :=
    the_bare_original_smooth_stationary_quotient_retracts_from_its_own_simply_connected_Doc_before_either_maximal_section H
  letI : Fintype I := Fintype.ofFinite I
  let J : Finset I := Finset.univ
  have all (i:I) : i∈J := Finset.mem_univ i
  have apart : Pairwise (fun i j=>Disjoint ((C i).U : Set Q) ((C j).U : Set Q)) :=
    fun _ _ ij => (sep ij).mono (fun _ hx=>hx.1) (fun _ hx=>hx.1)
  let K := originalDistinctAngularEndCut C b J
  have exactCut : K=(⋃i,originalNativeLogStrictDepth (E i) (b i))ᶜ := by
    ext q
    constructor
    · intro h z
      obtain ⟨i,iq⟩:=mem_iUnion.mp z
      have hi := h i (all i)
      rw [show (C i).closedCore (b i)=(originalNativeLogStrictDepth (E i) (b i))ᶜ
        from the_physical_late_log_collar_has_exactly_the_old_strict_tail_at_each_later_cut
          (E i) (tar i) (ad i) (closed i) (db i)] at hi
      exact hi iq
    · intro h i _
      rw [show (C i).closedCore (b i)=(originalNativeLogStrictDepth (E i) (b i))ᶜ
        from the_physical_late_log_collar_has_exactly_the_old_strict_tail_at_each_later_cut
          (E i) (tar i) (ad i) (closed i) (db i)]
      exact fun iq=>h (mem_iUnion.mpr ⟨i,iq⟩)
  have kp : IsCompact K := exactCut.symm ▸ compact
  obtain ⟨rel,covers⟩:=
    every_actual_distinct_old_angular_boundary_class_generates_the_absolute_second_class_of_the_same_compact_cut_before_any_sphere_replacement
      C b db apart J kp
  refine ⟨J,all,exactCut,rel,?_,covers⟩
  intro i base z zc
  exact every_original_differently_typed_end_in_the_same_actual_compact_truncation_has_zero_first_singular_homology_in_its_own_unreplaced_angular_coordinates
    C b db apart J kp i (all i) base z zc

def actualCountedNativeAngles {I : Type*} (Y : I→Type u) : Option I→Type u
  | none=>ULift.{u} ActualEndUnitSphere
  | some i=>Y i

instance {I : Type*} (Y:I→Type u) [∀i,TopologicalSpace (Y i)] (i:Option I) :
    TopologicalSpace (actualCountedNativeAngles Y i) := by
  cases i <;> unfold actualCountedNativeAngles <;> infer_instance

/-- The same finite cut, its intrinsic boundary, and its unchanged angular
homology, using exactly the original compact carrier and boundary types. -/
def ActualCountedFiniteCutHomology {Q I : Type*} [TopologicalSpace Q]
    {Y : I→Type u} [∀i,TopologicalSpace (Y i)]
    (C : ∀i:Option I,ActualTopologicalProductCollar Q (actualCountedNativeAngles Y i))
    (h : Option I→ℝ) (J : Finset (Option I)) : Prop :=
  let K := originalDistinctAngularEndCut C h J
  let B := actualDistinctOriginalCutBoundary C h J
  IsCompact K ∧ IsZero (originalRelativeSingularH2 B) ∧
    (∀ (i:I) (_base:Y i) (z:NativeChain (Y i) 1),nativeDel1 (Y i) z=0→
      ∃ w:NativeChain (Y i) 2,nativeDel2 (Y i) w=z) ∧
    ∀ z : NativeChain K 2,nativeDel2 K z=0→
      ∃ (w : NativeChain B 2) (u : NativeChain K 3),
        nativeDel2 B w=0 ∧ z=nativeSubspacePush B 2 w+nativeDel3 K u

theorem the_same_actual_outer_and_inner_log_charts_pay_the_original_boundary_homology_before_either_maximal_graph
    (H : ClassificationInput (M:=M) (S:=S)) {I : Type*} [Finite I]
    {Y : I→Type u} [∀i,TopologicalSpace (Y i)]
    (outer : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (inner : ∀i,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Y i))
    (a d : ℝ) (lo : I→ℝ) (ad : a≤d)
    (ot : outer.target=Ioi a ×ˢ (univ : Set ActualEndUnitSphere))
    (it : ∀i,(inner i).target=Ioi (lo i) ×ˢ (univ : Set (Y i)))
    (oc : ∀b>d,IsClosed {q|q∈outer.source ∧ b≤(outer q).1})
    (ic : ∀i,∀b>lo i,IsClosed {q|q∈(inner i).source ∧ b≤(inner i q).1})
    (apart : Pairwise (fun i j=>Disjoint (inner i).source (inner j).source))
    (sep : ∀i,Disjoint (inner i).source outer.source)
    (late : IsCompact (originalNativeLogStrictDepth outer (d+1) ∪
      ⋃i,originalNativeLogStrictDepth (inner i) (lo i+1))ᶜ) :
    let Q := OrbitSpace H.flow H.outside
    let h (j:Option I) := j.elim (d+1) (fun i=>lo i+1)
    ∃ (C : ∀j:Option I,ActualTopologicalProductCollar Q (actualCountedNativeAngles Y j))
      (J : Finset (Option I)),
      (∀i,i∈J) ∧
      originalDistinctAngularEndCut C h J =
        (originalNativeLogStrictDepth outer (d+1) ∪
          ⋃i,originalNativeLogStrictDepth (inner i) (lo i+1))ᶜ ∧
      ActualCountedFiniteCutHomology C h J := by
  classical
  intro Q h
  let W := actualCountedNativeAngles Y
  let lift : (ℝ×ActualEndUnitSphere)≃ₜ(ℝ×W none) :=
    (Homeomorph.refl ℝ).prodCongr Homeomorph.ulift.symm
  let L := outer.trans lift.toOpenPartialHomeomorph
  have LS : L.source=outer.source := by
    ext q
    change q∈outer.source ∧ lift (outer q)∈(univ : Set (ℝ×W none)) ↔ q∈outer.source
    simp
  have LT : L.target=Ioi a ×ˢ (univ : Set (W none)) := by
    ext x
    change x∈(univ : Set (ℝ×W none)) ∧ lift.symm x∈outer.target ↔
      x∈Ioi a ×ˢ (univ : Set (W none))
    rw [ot]
    simp only [mem_univ,true_and,mem_prod,and_true]
    rfl
  have depth (q:Q) : (L q).1=(outer q).1 := rfl
  let E : ∀i:Option I,OpenPartialHomeomorph Q (ℝ×W i)
    | none=>L
    | some i=>inner i
  let f (j:Option I) := j.elim a lo
  let g (j:Option I) := j.elim d lo
  have et : ∀j,(E j).target=Ioi (f j) ×ˢ (univ : Set (W j)) := by
    rintro (_|i)
    · exact LT
    · exact it i
  have fg : ∀i,f i≤g i := by
    rintro (_|i)
    · exact ad
    · exact le_rfl
  have gh : ∀i,g i<h i := by
    rintro (_|i)
    · exact lt_add_one _
    · exact lt_add_one _
  have close : ∀i,∀b>g i,IsClosed {q|q∈(E i).source ∧ b≤(E i q).1} := by
    rintro (_|i) b hb
    · change IsClosed {q|q∈L.source ∧ b≤(L q).1}
      simpa only [LS,depth] using oc b hb
    · exact ic i b hb
  have ds : Pairwise (fun i j=>Disjoint (E i).source (E j).source) := by
    rintro (_|i) (_|j) ne
    · exact (ne rfl).elim
    · change Disjoint L.source (inner j).source
      rw [LS]
      exact (sep j).symm
    · change Disjoint (inner i).source L.source
      rw [LS]
      exact sep i
    · exact apart (fun same=>ne (congrArg some same))
  have formula : (⋃ j,originalNativeLogStrictDepth (E j) (h j))=
      originalNativeLogStrictDepth outer (d+1) ∪
        ⋃ i,originalNativeLogStrictDepth (inner i) (lo i+1) := by
    ext q
    constructor
    · intro ht
      obtain ⟨o,ho⟩:=mem_iUnion.mp ht
      cases o with
      | none =>
        change q∈L.source ∧ d+1<(L q).1 at ho
        exact Or.inl ⟨LS ▸ ho.1,depth q ▸ ho.2⟩
      | some i => exact Or.inr (mem_iUnion.mpr ⟨i,ho⟩)
    · rintro (ho|hi)
      · exact mem_iUnion.mpr ⟨none,show q∈L.source ∧ d+1<(L q).1
          from ⟨LS.symm ▸ ho.1,(depth q).symm ▸ ho.2⟩⟩
      · obtain ⟨i,hi⟩:=mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨some i,hi⟩
  have cmp : IsCompact (⋃j,originalNativeLogStrictDepth (E j) (h j))ᶜ := by
    rw [formula]
    exact late
  let C (i:Option I) : ActualTopologicalProductCollar Q (W i) :=
    originalPhysicalLogCollarOfNativeChart (E i) (et i) (fg i) (close i)
  obtain ⟨J,all,same,rel,ang,rep⟩ :=
    the_same_original_finite_log_collar_family_already_pays_its_actual_cut_pair_and_all_its_unreplaced_angular_cycles
      H E f g h et fg gh close ds cmp
  have cutCompact : IsCompact (originalDistinctAngularEndCut C h J) := by
    rw [same]
    exact cmp
  have cutFormula : originalDistinctAngularEndCut C h J =
      (originalNativeLogStrictDepth outer (d+1) ∪
        ⋃i,originalNativeLogStrictDepth (inner i) (lo i+1))ᶜ := by
    rw [same,formula]
  refine ⟨C,J,all,cutFormula,?_⟩
  unfold ActualCountedFiniteCutHomology
  exact ⟨cutCompact,rel,fun i base z zc=>ang (some i) base z zc,rep⟩

#print axioms the_bare_original_smooth_stationary_quotient_retracts_from_its_own_simply_connected_Doc_before_either_maximal_section
#print axioms the_same_original_finite_log_collar_family_already_pays_its_actual_cut_pair_and_all_its_unreplaced_angular_cycles
#print axioms the_same_actual_outer_and_inner_log_charts_pay_the_original_boundary_homology_before_either_maximal_graph
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
