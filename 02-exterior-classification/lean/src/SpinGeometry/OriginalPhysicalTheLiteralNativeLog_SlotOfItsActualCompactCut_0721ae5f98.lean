import C30RSeatSpin.OriginalPhysicalEveryDistinctActualEndAngleHasZeroFirstSingularHomologyBeforeAnySphereIdentification
import C30RSeatSpin.OriginalPhysicalTheActualStationaryQuotientAndItsTrueSphericalCutSupplyItsOriginalMarkedSpinAndADMFrame

/-! On the original stationary quotient take the actual, differently typed
logarithmic end charts, including the old ADM end. Start them later if an
existing closed-depth estimate only holds sufficiently deep. Their original
angles and their depths are unchanged. The complement of their *strict*
deep tails is exactly the compact truncation used to prove vanishing of
every original angular first mod-two singular class. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology Tod4 RestHarmonic SpatialChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def originalNativeLogStrictDepth (e : OpenPartialHomeomorph X (ℝ×Y)) (d : ℝ) : Set X :=
  {q|q∈e.source ∧ d<(e q).1}

theorem originalNativeLogStrictDepth_isOpen (e : OpenPartialHomeomorph X (ℝ×Y)) (d : ℝ) :
    IsOpen (originalNativeLogStrictDepth e d) :=
  (e.continuousOn.fst).isOpen_inter_preimage e.open_source isOpen_Ioi

def originalPhysicalLogCollarOfNativeChart
    (e : OpenPartialHomeomorph X (ℝ×Y)) {a d : ℝ}
    (tar : e.target=Ioi a ×ˢ (univ : Set Y)) (ad : a≤d)
    (closed : ∀ b>d,IsClosed {q:X|q∈e.source ∧ b≤(e q).1}) :
    ActualTopologicalProductCollar X Y := by
  let U : TopologicalSpace.Opens X := ⟨originalNativeLogStrictDepth e d,originalNativeLogStrictDepth_isOpen e d⟩
  have trg (p : Y×Ioi d) : (p.2.val,p.1)∈e.target := by
    rw [tar]
    exact ⟨ad.trans_lt p.2.property,mem_univ _⟩
  let f (q : U) : Y×Ioi d :=
    ((e q.val).2,⟨(e q.val).1,q.property.2⟩)
  let raw (p : Y×Ioi d) : ℝ×Y := (p.2.val,p.1)
  let inv (p : Y×Ioi d) : U :=
    ⟨e.symm (raw p),e.map_target (trg p),by
      rw [e.right_inv (trg p)]
      exact p.2.property⟩
  have ec : Continuous (fun x : U=>e x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (e.continuousOn.mono (fun _ h=>h.1))
  have rawc : Continuous raw := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have invc : Continuous (e.symm ∘ raw) :=
    continuousOn_univ.mp
      (e.continuousOn_symm.comp rawc.continuousOn (fun p _=>trg p))
  let c : U≃ₜ Y×Ioi d := {
    toFun:=f
    invFun:=inv
    left_inv:=fun q=>Subtype.ext (e.left_inv q.property.1)
    right_inv:=fun p=>Prod.ext (congrArg Prod.snd (e.right_inv (trg p)))
      (Subtype.ext (congrArg Prod.fst (e.right_inv (trg p))))
    continuous_toFun:=ec.snd.prodMk (ec.fst.subtype_mk _)
    continuous_invFun:=invc.subtype_mk _
  }
  refine ⟨U,d,c,?_⟩
  intro b hb
  change IsClosed {q:X|∃ h : q∈originalNativeLogStrictDepth e d,b≤(e q).1}
  convert closed b hb using 1
  ext q
  constructor
  · rintro ⟨h,le⟩
    exact ⟨h.1,le⟩
  · rintro ⟨h,le⟩
    exact ⟨⟨h,hb.trans_le le⟩,le⟩

theorem the_physical_late_log_collar_keeps_the_literal_original_inverse_at_every_depth_and_angle
    (e : OpenPartialHomeomorph X (ℝ×Y)) {a d : ℝ}
    (tar : e.target=Ioi a ×ˢ (univ : Set Y)) (ad : a≤d)
    (closed : ∀ b>d,IsClosed {q:X|q∈e.source ∧ b≤(e q).1})
    (p : Y×Ioi d) :
    ((originalPhysicalLogCollarOfNativeChart e tar ad closed).coordinates.symm p).val =
      e.symm (p.2.val,p.1) := rfl

theorem the_physical_late_log_collar_has_exactly_the_old_strict_tail_at_each_later_cut
    (e : OpenPartialHomeomorph X (ℝ×Y)) {a d b : ℝ}
    (tar : e.target=Ioi a ×ˢ (univ : Set Y)) (ad : a≤d)
    (closed : ∀ h>d,IsClosed {q:X|q∈e.source ∧ h≤(e q).1}) (db : d<b) :
    (originalPhysicalLogCollarOfNativeChart e tar ad closed).closedCore b =
      (originalNativeLogStrictDepth e b)ᶜ := by
  ext q
  change (∀ h : q∈originalNativeLogStrictDepth e d,(e q).1≤b) ↔
    ¬(q∈e.source ∧ b<(e q).1)
  constructor
  · rintro r ⟨s,g⟩
    exact (not_lt_of_ge (r ⟨s,db.trans g⟩)) g
  · intro h z
    exact le_of_not_gt (fun gt=>h ⟨z.1,gt⟩)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_actual_old_Doc_and_its_literal_finite_log_roster_pay_every_one_cycle_of_each_original_angular_label_before_any_sphere_assumption
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    {I : Type w} [Finite I] {A : I→Type v} [∀ i,TopologicalSpace (A i)]
    (e : ∀ i,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×A i))
    (a d b : I→ℝ) (tar : ∀i,(e i).target=Ioi (a i) ×ˢ (univ : Set (A i)))
    (ad : ∀i,a i≤d i) (db : ∀i,d i<b i)
    (closed : ∀i,∀h>d i,IsClosed {q|q∈(e i).source ∧ h≤(e i q).1})
    (sep : Pairwise (fun i j=>Disjoint (e i).source (e j).source))
    (compact : IsCompact (⋃i,originalNativeLogStrictDepth (e i) (b i))ᶜ)
    (i : I) (base : A i) (z : NativeChain (A i) 1) (zc : nativeDel1 (A i) z=0) :
    ∃ u : NativeChain (A i) 2,nativeDel2 (A i) u=z := by
  classical
  let Q := OrbitSpace H.flow H.outside
  letI : T2Space Q := H.actualOutsideOrbitT2
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace (H:=SpaceModel) _
  letI : SimplyConnectedSpace Q := rest_mass_actual_original_B_simply_connected H τ D
  letI : Fintype I := Fintype.ofFinite I
  let C (j : I) : ActualTopologicalProductCollar Q (A j) :=
    originalPhysicalLogCollarOfNativeChart (e j) (tar j) (ad j) (closed j)
  have disj : Pairwise (fun j k=>Disjoint ((C j).U:Set Q) ((C k).U:Set Q)) := by
    intro j k ne
    exact (sep ne).mono (fun _ h=>h.1) (fun _ h=>h.1)
  have cmp : IsCompact (originalDistinctAngularEndCut C b (Finset.univ : Finset I)) := by
    convert compact using 1
    ext q
    change (∀j∈(Finset.univ : Finset I),q∈(C j).closedCore (b j)) ↔
      q∈(⋃j,originalNativeLogStrictDepth (e j) (b j))ᶜ
    simp only [Finset.mem_univ,true_implies,mem_compl_iff,mem_iUnion,not_exists]
    constructor
    · intro belong j
      have h := belong j
      rw [show (C j).closedCore (b j)=
        (originalNativeLogStrictDepth (e j) (b j))ᶜ from
        the_physical_late_log_collar_has_exactly_the_old_strict_tail_at_each_later_cut
          (e j) (tar j) (ad j) (closed j) (db j)] at h
      exact h
    · intro belong j
      rw [show (C j).closedCore (b j)=
        (originalNativeLogStrictDepth (e j) (b j))ᶜ from
        the_physical_late_log_collar_has_exactly_the_old_strict_tail_at_each_later_cut
          (e j) (tar j) (ad j) (closed j) (db j)]
      exact belong j
  exact every_original_differently_typed_end_in_the_same_actual_compact_truncation_has_zero_first_singular_homology_in_its_own_unreplaced_angular_coordinates
    C b db disj Finset.univ cmp i (Finset.mem_univ i) base z zc

#print axioms the_physical_late_log_collar_keeps_the_literal_original_inverse_at_every_depth_and_angle
#print axioms the_physical_late_log_collar_has_exactly_the_old_strict_tail_at_each_later_cut
#print axioms the_actual_old_Doc_and_its_literal_finite_log_roster_pay_every_one_cycle_of_each_original_angular_label_before_any_sphere_assumption
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
