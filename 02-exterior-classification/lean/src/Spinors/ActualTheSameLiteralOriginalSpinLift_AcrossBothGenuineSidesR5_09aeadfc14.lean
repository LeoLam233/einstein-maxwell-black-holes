import integration_tod3.SpinActualTheChosenCrossingAutomaticallyHasAllAmbientSpinComparisonsFromOneTrueSphericalInwardHalfR4
import integration_tod3.SpinActualTheExactGenuineNegativeHalfInheritsTheOriginalNativeSpinStructureThroughTheActualDoubleReflectionR4
import integration_tod3.SpinActualTheRealAnnularCopyReversesThePhysicalFrameOrientationAndItsNegativeCoframeRestoresTheSameSeamHandednessR3

/-!
No independent coframe sign on the copied side of the real crossing.
The copy has negative coframe and the actual annular coordinate
inversion has negative Jacobian. Each pair of determinants cancels
at the same reflected physical event, so both half comparisons use
one and the same oriented physical coframe of the doubled metric.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford SpinObstruction
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_inward_annular_coframe_is_the_same_ambient_frame_applied_to_the_actual_crossing_Jacobian
    {U : Set M} (Uo : IsOpen U) [Nonempty U]
    (F : ActualC30RMarkedSpinLift (A.restrictOpen U Uo)) (o : M) (p x : U)
    (hx : x.val∈(A.chart o).source) :
    let e:=actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o
    actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p (e x)=
      F.coframe p (A.chart p.val x.val)*
        actualSpatialTransferMatrix (fderiv ℝ (A.transition o p.val) (A.chart o x.val)) := by
  intro e
  have h : x∈e.source := by
    rw [show e.source=Subtype.val ⁻¹' (A.chart o).source from A.actualSpinInwardCrossing_source Uo o]
    exact hx
  have read := (A.actual_spin_the_two_transition_germs_of_the_same_inward_crossing_and_native_half_chart_are_exactly_their_original_ambient_germs
    Uo o p).1 _ (e.map_source h)
  change F.coframe p (actualSpinAnnularForward e ((A.restrictOpen U Uo).chart p) (e x)) *
    actualSpatialTransferMatrix (fderiv ℝ (actualSpinAnnularForward e ((A.restrictOpen U Uo).chart p)) (e x))=_
  rw [read.fderiv_eq,read.eq_of_nhds,A.actualSpinInwardCrossing_point Uo o x]
  unfold ActualSpatialMetricAtlas.transition
  rw [(A.chart o).left_inv hx]

theorem actual_spin_one_true_crossing_with_its_actual_annular_reflection_and_one_original_spin_lift_has_the_same_handedness_in_both_physical_half_lifts
    {U : Set M} (Uo : IsOpen U) [Nonempty U] (ρ : M≃ₜ M) (inv : ∀ x,ρ (ρ x)=x)
    (copy : ∀ p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (A.chart p.val))
    (sm : ∀ a b,ContDiffOn ℝ ∞ (A.transition a b) (A.spinOverlap a b))
    (o : M) (keep : ∀ x∈(A.chart o).source,ρ x∈(A.chart o).source)
    (nz : ∀ x∈(A.chart o).source,A.chart o x≠0)
    (ret : ∀ x∈(A.chart o).source,A.chart o (ρ x)=((‖A.chart o x‖^2)⁻¹:ℝ) • A.chart o x)
    (F : ActualC30RMarkedSpinLift (A.restrictOpen U Uo)) :
    let V := ρ ⁻¹' U
    let Vo := Uo.preimage ρ.continuous
    let J := actualSpinTheTrueCopiedHalfHomeomorph U ρ
    letI : Nonempty V := ⟨J.symm (Classical.choice inferInstance)⟩
    let e := actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o
    let e' := actualSpinTheInwardRestrictionOfTheChosenCrossingChart Vo A o
    (K : ActualC30RMarkedSpinLift (A.restrictOpen V Vo)) →
    (∀ p y,K.coframe p y= -F.coframe (J p) y) →
    e.source → IsPreconnected e.source →
    ∃ s : ℝ,s*s=1 ∧
      (∀ p x,x∈e.source→x∈((A.restrictOpen U Uo).chart p).source→
        restMassActualDetOrientation (actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p (e x)).det=s) ∧
      ∀ p x,x∈e'.source→x∈((A.restrictOpen V Vo).chart p).source→
        restMassActualDetOrientation (actualSpinAnnulusPhysicalFrameCovectors K.asPhysicalPrelift e' p (e' x)).det=s := by
  intro V Vo J e e' K frames base conn
  let _ : Nonempty V := ⟨J.symm (Classical.choice (inferInstance : Nonempty U))⟩
  have sd (p : U) := A.actual_spin_the_true_inward_crossing_reads_both_ambient_chart_overlaps_and_all_smooth_coordinate_jets_at_their_own_angles Uo o p sm
  obtain ⟨s,ss,pos⟩ := actual_spin_one_true_connected_annular_room_has_a_single_original_handedness_from_its_native_spin_lift F e base conn
    (fun p=>(sd p).2.2.1) (fun p=>(sd p).2.2.2)
  refine ⟨s,ss,pos,?_⟩
  intro p x xe xp
  let j := J p
  let y := J x
  have xe₀ : x.val∈(A.chart o).source := by
    change x∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Vo A o).source at xe
    rwa [A.actualSpinInwardCrossing_source Vo o] at xe
  have ye₀ : y.val∈(A.chart o).source := keep _ xe₀
  have ye : y∈e.source := by
    change y∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o).source
    rwa [A.actualSpinInwardCrossing_source Uo o]
  have xp₀ := A.restrictOpenChart_mem_ambient V Vo p x xp
  have cj : A.chart p.val=ρ.toOpenPartialHomeomorph.trans (A.chart j.val) :=
    (congrArg A.chart (inv p.val)).symm.trans (copy j)
  have yj₀ : y.val∈(A.chart j.val).source := by
    rw [cj,OpenPartialHomeomorph.trans_source] at xp₀
    exact xp₀.2
  have yj : y∈((A.restrictOpen U Uo).chart j).source := by
    change y∈(A.restrictOpenChart U Uo j).source
    rwa [A.restrictOpenChart_source U Uo j]
  have coord : A.chart p.val x.val=A.chart j.val y.val := by
    rw [cj]
    rfl
  have rev : ρ y.val=x.val := inv x.val
  have iy : A.chart o y.val∈(A.spinOverlap o j.val : Set SpaceModel) := by
    refine ⟨(A.chart o).map_source ye₀,?_⟩
    change (A.chart o).symm (A.chart o y.val)∈(A.chart j.val).source
    rw [(A.chart o).left_inv ye₀]
    exact yj₀
  have df : DifferentiableAt ℝ (A.chart j.val ∘ (A.chart o).symm) (A.chart o y.val) :=
    ((sm o j.val _ iy).contDiffAt ((A.spinOverlap o j.val).isOpen.mem_nhds iy)).differentiableAt (by simp)
  have sign := actual_spin_the_same_true_crossing_sees_identical_handedness_from_the_original_frame_and_its_literal_opposite_copy
    (A.chart o) (A.chart j.val) (A.chart p.val) ρ inv cj y.val ye₀ (rev.symm ▸ xe₀)
    (rev.symm ▸ nz x.val xe₀) ret df (F.coframe j (A.chart j.val y.val))
  rw [rev] at sign
  have plus := actual_spin_the_inward_annular_coframe_is_the_same_ambient_frame_applied_to_the_actual_crossing_Jacobian Uo F o j y ye₀
  have minus := actual_spin_the_inward_annular_coframe_is_the_same_ambient_frame_applied_to_the_actual_crossing_Jacobian Vo K o p x xe₀
  change restMassActualDetOrientation (actualSpinAnnulusPhysicalFrameCovectors K.asPhysicalPrelift e' p (e' x)).det=_
  rw [minus,frames,coord]
  calc
    _=restMassActualDetOrientation (F.coframe j (A.chart j.val y.val)*
          actualSpatialTransferMatrix (fderiv ℝ (A.transition o j.val) (A.chart o y.val))).det := sign
    _=s := by rw [←plus]; exact pos j y ye yj

#print axioms actual_spin_the_inward_annular_coframe_is_the_same_ambient_frame_applied_to_the_actual_crossing_Jacobian
#print axioms actual_spin_one_true_crossing_with_its_actual_annular_reflection_and_one_original_spin_lift_has_the_same_handedness_in_both_physical_half_lifts
end
end EMClassification.Tod3.SpinEnd
