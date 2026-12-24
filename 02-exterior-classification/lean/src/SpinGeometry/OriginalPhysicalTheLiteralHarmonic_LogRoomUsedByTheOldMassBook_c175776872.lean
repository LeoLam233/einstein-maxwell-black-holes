import C30RTod5TheSameActualMatchedStationaryProductKeepsOneRestrictedHarmonicCartesianZeroSectionAndItsOriginalInnerRooms

namespace EMClassification.Tod4
open Set Filter Function Topology Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S I : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M := M) (S := S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

/-- Restrict the *existing* Cartesian printer to the exact outer room
of the matched log book, at its existing physical threshold B. Both
total functions, the original time-zero events, and the full inner
roster stay unchanged. The resulting source is literally the room
required by the old mass and later forward classification book. -/
theorem c30rTod5_the_same_matched_outer_log_room_is_the_literal_restricted_original_Harmonic_cartesian_domain_for_the_old_mass
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (C : ActualGraphNativeLogClockCollars Q (Option I))
    (k : OpenPartialHomeomorph Q SpaceModel) (eAF : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (B : ℝ) (native : C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains D k eAF B)
    (room : (C.room none : Set Q) = eAF.source)
    (depth : ∀ q∈eAF.source, C.depth none q = Real.log ‖k q‖) :
    letI := H.actualOrbitChartedSpace
    ∃ eOld : OpenPartialHomeomorph Q SpaceModel,
      D.productRadius≤B ∧ D.cutRadius≤B ∧ 0<B ∧
      eOld.target={x : SpaceModel | B<‖x‖} ∧ eOld.source=(C.room none : Set Q) ∧
      (eOld : Q→SpaceModel)=(k : Q→SpaceModel) ∧
      (eOld.symm : SpaceModel→Q)=(k.symm : SpaceModel→Q) ∧
      ContMDiffOn CutModel CutModel ∞ eOld eOld.source ∧
      ContMDiffOn CutModel CutModel ∞ eOld.symm eOld.target ∧
      (∀ q∈eOld.source,C.depth none q=Real.log ‖eOld q‖) ∧
      ∀ y∈eOld.target,(D.product (0,eOld.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y) := by
  letI := H.actualOrbitChartedSpace
  obtain ⟨R,RB,rp,rd,KT,ES,kC,kI,cut⟩ := native
  let U : Set SpaceModel := {x : SpaceModel | B<‖x‖}
  have Uo : IsOpen U := isOpen_lt continuous_const continuous_norm
  let E := (k.symm.restrOpen U Uo).symm
  have target : E.target=U := by
    ext y
    change (y∈k.target ∧ B<‖y‖) ↔ B<‖y‖
    rw [KT]
    exact ⟨And.right,fun hy=>⟨RB.trans hy,hy⟩⟩
  have source : E.source=eAF.source := by
    change {q : Q | q∈k.source ∧ B<‖k q‖}=eAF.source
    exact ES.symm
  have forward : (E : Q→SpaceModel)=(k : Q→SpaceModel) := rfl
  have backward : (E.symm : SpaceModel→Q)=(k.symm : SpaceModel→Q) := rfl
  have incS : E.source⊆k.source := fun _ h=>h.1
  have incT : E.target⊆k.target := fun _ h=>h.1
  refine ⟨E,rp.trans RB.le,rd.trans RB.le,(D.productRadiusPos.trans_le rp).trans RB,
    target,source.trans room.symm,forward,backward,?_,?_,?_,?_⟩
  · simpa only [forward] using kC.mono incS
  · simpa only [backward] using kI.mono incT
  · intro q h
    exact depth q (source ▸ h)
  · intro y hy
    exact cut y (incT hy)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_matched_outer_log_room_is_the_literal_restricted_original_Harmonic_cartesian_domain_for_the_old_mass
