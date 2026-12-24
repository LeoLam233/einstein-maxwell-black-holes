import integration_tod3.SpinActualMarkedRangeLocalSmooth
import integration_tod3.SpinActualWrittenVolumeAETransfer
import integration_tod3.SpinActualLocalRepresentativeGlue
import integration_tod3.RestActualMassPositiveAtlas

/-! Countable gluing of the same physical annihilator's local
smooth readings. Genuine positive volume makes agreement a.e.
on an actual overlap exact, before choosing any global section. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def readAt (F : ActualC30RMarkedSpinLift A) (p x : M) (s : F.PhysicalFiber x) : Spin := by
  classical
  exact if hp : x∈(A.chart p).source then F.read ⟨p,hp⟩ s else 0

def writeAt (F : ActualC30RMarkedSpinLift A) (p x : M) (s : Spin) : F.PhysicalFiber x := by
  classical
  exact if hp : x∈(A.chart p).source then F.write ⟨p,hp⟩ s else F.realZero x

theorem readAt_actual (F : ActualC30RMarkedSpinLift A) {p x : M}
    (hp : x∈(A.chart p).source) (s : F.PhysicalFiber x) :
    F.readAt p x s=F.read ⟨p,hp⟩ s := by
  unfold readAt
  rw [dite_eq_left hp]

theorem writeAt_actual (F : ActualC30RMarkedSpinLift A) {p x : M}
    (hp : x∈(A.chart p).source) (s : Spin) :
    F.writeAt p x s=F.write ⟨p,hp⟩ s := by
  unfold writeAt
  rw [dite_eq_left hp]

theorem readAt_writeAt_actual_overlap (F : ActualC30RMarkedSpinLift A) {p q x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (s : Spin) :
    F.readAt p x (F.writeAt q x s)=nativeSpinQAction (F.lift q p x) s := by
  rw [F.readAt_actual hp,F.writeAt_actual hq]
  rfl

theorem writeAt_readAt_in_actual_chart (F : ActualC30RMarkedSpinLift A) {p x : M}
    (hp : x∈(A.chart p).source) :
    LeftInverse (F.writeAt p x) (F.readAt p x) := by
  intro s
  rw [F.readAt_actual hp,F.writeAt_actual hp]
  exact F.write_read_in_own_chart ⟨p,hp⟩ s

structure NativeLocalRepresentative (F : ActualC30RMarkedSpinLift A)
    (u : ∀ x,F.PhysicalFiber x) (p : M) where
  domain : Set SpaceModel
  openDomain : IsOpen domain
  center : A.chart p p∈domain
  inside : domain⊆(A.chart p).target
  z : SpaceModel→Spin
  smooth : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) domain
  equality : z=ᵐ[(MeasureTheory.volume : Measure SpaceModel).restrict domain] F.writtenSection u p
  diracZero : ∀ y∈domain,F.chartDirac p z y=0

namespace NativeLocalRepresentative
variable {F : ActualC30RMarkedSpinLift A} {u : ∀ x,F.PhysicalFiber x} {p : M}

def nativeRegion (R : F.NativeLocalRepresentative u p) : Set M := A.physicalImage p R.domain

theorem physical_to_written (R : F.NativeLocalRepresentative u p) {x : M} (hx : x∈R.nativeRegion) :
    x∈(A.chart p).source ∧ A.chart p x∈R.domain := by
  obtain ⟨y,hy,E⟩ := hx
  have H := (A.chart p).map_target (R.inside hy)
  have K : A.chart p x=y := E ▸ (A.chart p).right_inv (R.inside hy)
  exact ⟨E ▸ H,K.symm ▸ hy⟩

theorem written_to_physical (R : F.NativeLocalRepresentative u p) {y : SpaceModel} (hy : y∈R.domain) :
    (A.chart p).symm y∈R.nativeRegion := ⟨y,hy,rfl⟩

theorem original_center_in_nativeRegion (R : F.NativeLocalRepresentative u p) : p∈R.nativeRegion :=
  ⟨A.chart p p,R.center,(A.chart p).left_inv (A.memSource p)⟩

theorem nativeRegion_open (R : F.NativeLocalRepresentative u p) : IsOpen R.nativeRegion :=
  A.physicalImage_open p R.openDomain R.inside

theorem writtenRep_continuous_on_physical_region (R : F.NativeLocalRepresentative u p) :
    ContinuousOn (R.z ∘ A.chart p) R.nativeRegion := by
  have H : ContinuousOn R.z R.domain := by
    rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
    intro y
    exact continuousAt_pi.mpr (fun a=>
      ((continuousOn_iff_continuous_domRestrict.mp (R.smooth a).continuousOn).continuousAt))
  exact H.comp ((A.chart p).continuousOn.mono (fun _ hy=>(R.physical_to_written hy).1))
    (fun _ hy=>(R.physical_to_written hy).2)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

theorem writtenRep_agrees_on_same_physical_measure (R : F.NativeLocalRepresentative u p) :
    (R.z ∘ A.chart p)=ᵐ[A.volume.restrict R.nativeRegion] (fun x=>F.readAt p x (u x)) := by
  have U := A.native_ae_statement_pushes_to_same_physical_window p R.openDomain.measurableSet R.inside
    (fun y=>R.z y=F.writtenSection u p y) R.equality
  filter_upwards [U,ae_restrict_mem R.nativeRegion_open.measurableSet] with x H hx
  have pS := (R.physical_to_written hx).1
  change R.z (A.chart p x)=_
  rw [H,F.writtenSection_at_actual_point u pS,F.readAt_actual pS]

end NativeLocalRepresentative

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

theorem actual_nativeLocalRepresentatives_agree_in_physical_bundle
    (F : ActualC30RMarkedSpinLift A) (u : ∀ x,F.PhysicalFiber x)
    (R : ∀ p,F.NativeLocalRepresentative u p) :
    ∃ t : ∀ x,F.PhysicalFiber x,
      (∀ p y,y∈(R p).domain→F.writtenSection t p y=(R p).z y) ∧
      (∀ᵐ x ∂A.volume,t x=u x) := by
  let V := fun p=>(R p).nativeRegion
  have op (p : M) : IsOpen (V p) := (R p).nativeRegion_open
  have covers : univ⊆⋃ p,V p := fun x _=>mem_iUnion.mpr ⟨x,(R x).original_center_in_nativeRegion⟩
  obtain ⟨sel,cs⟩ := isLindelof_univ.indexed_countable_subcover V op covers
  let W := V ∘ sel
  let rep := fun i=>((R (sel i)).z ∘ A.chart (sel i))
  have L₁ (i j : ℕ) :
      ContinuousOn (fun x=>F.readAt (sel i) x (F.writeAt (sel j) x (rep j x))) (W i∩W j) := by
    have Q : ContinuousOn (F.lift (sel j) (sel i)) (W i∩W j) :=
      (F.actual_marked_lift_continuous_on_physical_overlap (sel j) (sel i)).mono
        (fun _ hy=>⟨((R (sel j)).physical_to_written hy.2).1,((R (sel i)).physical_to_written hy.1).1⟩)
    have G : ContinuousOn (rep j) (W i∩W j) :=
      (R (sel j)).writtenRep_continuous_on_physical_region.mono inter_subset_right
    exact (actual_native_spin_quaternion_action_continuous.comp_continuousOn (Q.prodMk G)).congr
      (fun x hx=>F.readAt_writeAt_actual_overlap ((R (sel i)).physical_to_written hx.1).1
        ((R (sel j)).physical_to_written hx.2).1 (rep j x))
  let _ : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
  obtain ⟨t,reads,ae⟩ := SpinWeak.actual_countable_local_representatives_glue
    (μ:=A.volume) F.PhysicalFiber u W (fun i=>op (sel i))
    (fun x=>mem_iUnion.mp (cs (mem_univ x))) (fun i=>F.readAt (sel i))
    (fun i=>F.writeAt (sel i))
    (fun i x hx=>F.writeAt_readAt_in_actual_chart ((R (sel i)).physical_to_written hx).1)
    rep (fun i=>(R (sel i)).writtenRep_continuous_on_physical_region) L₁
    (fun i=>(R (sel i)).writtenRep_agrees_on_same_physical_measure)
  refine ⟨t,?_,ae⟩
  intro p y hy
  let e := A.chart p
  let Q := R p
  have Ds : Q.nativeRegion⊆e.source := fun _ h=>(Q.physical_to_written h).1
  have H : (Q.z ∘ e)=ᵐ[A.volume.restrict Q.nativeRegion] (fun x=>F.readAt p x (t x)) := by
    have N := ae_restrict_of_ae (s:=Q.nativeRegion) ae
    filter_upwards [Q.writtenRep_agrees_on_same_physical_measure,N] with x hx E
    rw [E]
    exact hx
  have C : ContinuousOn (fun x=>F.readAt p x (t x)) Q.nativeRegion := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cs (mem_univ x))
    let P := W i
    have I : IsOpen P := op (sel i)
    have QP : ContinuousOn (fun z=>F.readAt p z (F.writeAt (sel i) z (rep i z))) (Q.nativeRegion∩P) := by
      have L : ContinuousOn (F.lift (sel i) p) (Q.nativeRegion∩P) :=
        (F.actual_marked_lift_continuous_on_physical_overlap (sel i) p).mono
          (fun _ hy=>⟨((R (sel i)).physical_to_written hy.2).1,Ds hy.1⟩)
      have D := (R (sel i)).writtenRep_continuous_on_physical_region.mono
        (show Q.nativeRegion∩P⊆P from inter_subset_right)
      exact (actual_native_spin_quaternion_action_continuous.comp_continuousOn (L.prodMk D)).congr
        (fun z hz=>F.readAt_writeAt_actual_overlap (Ds hz.1) ((R (sel i)).physical_to_written hz.2).1 (rep i z))
    have Wopen : IsOpen (Q.nativeRegion∩P) := Q.nativeRegion_open.inter I
    have Eq : (fun z=>F.readAt p z (F.writeAt (sel i) z (rep i z)))=ᶠ[𝓝 x]
        (fun z=>F.readAt p z (t z)) := by
      filter_upwards [Wopen.eventually_mem ⟨hx,hi⟩] with z hz
      have J := (F.writeAt_readAt_in_actual_chart ((R (sel i)).physical_to_written hz.2).1 (t z)).symm
      change t z=F.writeAt (sel i) z (F.readAt (sel i) z (t z)) at J
      rw [reads i z hz.2] at J
      rw [←J]
    exact (((QP x ⟨hx,hi⟩).continuousAt (Wopen.mem_nhds ⟨hx,hi⟩)).congr Eq).continuousWithinAt
  have point := MeasureTheory.Measure.eqOn_of_ae_eq H Q.writtenRep_continuous_on_physical_region C
    (by rw [Q.nativeRegion_open.interior_eq]; exact subset_closure)
  have yy := Q.written_to_physical hy
  have zP := point yy
  change Q.z (e (e.symm y))=F.readAt p (e.symm y) (t (e.symm y)) at zP
  rw [e.right_inv (Q.inside hy),F.readAt_actual (Ds yy)] at zP
  unfold writtenSection
  rw [dite_eq_left (Q.inside hy)]
  exact zP.symm

#print axioms NativeLocalRepresentative.writtenRep_agrees_on_same_physical_measure
#print axioms actual_nativeLocalRepresentatives_agree_in_physical_bundle
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford