import integration_tod3.RecoveryActualOriginalMarkedHarmonicReceiptAndSmallShear
import integration_tod3.RestActualOriginalHarmonicBChart

/-! Locate the original infinity mark before taking any flux: the
harmonic coordinate of the orbit of H.selectedEnd.ι(x) is exactly
the true old rest-frame-plus-correction G(x). Any smooth physical
clock on the same DOC has a smooth angular read on the original end. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_true_original_selected_orbit_has_harmonic_address
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ R≥D.productRadius,∃ e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      e.target={y|R<‖y‖} ∧ ContMDiffOn CutModel CutModel ∞ e e.source ∧
      ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∀ k : H.FarLabel,R<‖restMassActualHarmonicSpatialForwardFromRaw D.m D.u k.val‖→
        H.actualTailQuotient k∈e.source ∧ e (H.actualTailQuotient k)=restMassActualHarmonicSpatialForwardFromRaw D.m D.u k.val := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  obtain ⟨R,lb,e,d,s,si,reg⟩ := rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart H τ D
  refine ⟨R,lb,e,d,s,si,?_⟩
  intro k far
  let G := restMassActualHarmonicSpatialForwardFromRaw D.m D.u
  let g := restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ
  have ix := (rest_mass_actual_original_and_harmonic_spatial_maps_both_exact D.a D.a0 D.m D.u D.A.inverseChart D.left D.right τ).1 k.val
  let y := G k.val
  have gy : g y=k.val := ix
  have hy : y∈e.target := by rw [d]; exact far
  have mm := D.simultaneousCut y (lb.trans_lt far)
  have old := rest_mass_actual_same_spatial_inverse_reads_original_label D.a D.a0 D.m D.A.inverseChart τ y
  have point := mm.2.2.2 k (gy.symm.trans old)
  have p : (D.product (0,e.symm y)).val=(D.product (0,H.actualTailQuotient k)).val := (reg y hy).trans point.symm
  have q : e.symm y=H.actualTailQuotient k := congrArg Prod.snd (D.product.injective (Subtype.ext p))
  exact ⟨q ▸ e.map_target hy,q ▸ e.right_inv hy⟩

theorem actual_recovery_same_original_harmonic_address_is_smooth_on_raw_tail
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (x : SpaceModel) (far : ‖(normOriginalRestSpatialFrame D.m).symm.toContinuousLinearMap‖*D.preRadius<‖x‖) :
    ContDiffAt ℝ ∞ (restMassActualHarmonicSpatialForwardFromRaw D.m D.u) x := by
  let J := normOriginalRestActualFourFrame D.a D.a0 D.m
  let f := restTimeWrittenSlice 0
  have s : ContDiff ℝ ∞ f := contDiff_const.add restSpatialToSpaceTime.contDiff
  have πf (x : SpaceModel) : normOriginalRestDensitySpatialCL (f x)=x :=
    rest_mass_actual_harmonic_slice_density_projection 0 x
  have inD : J (f x)∈normActualRestPhysicalFarCoordinates D.preRadius :=
    rest_mass_actual_original_raw_far_is_same_preharmonic_far D.a D.a0 D.m D.preRadius (f x) (by rw [πf];exact far)
  have c := (D.A.coordinatesSmooth _ inD).contDiffAt (D.P.isOpen.mem_nhds inD)
  have eq : (fun z=>normOriginalRestDensitySpatialCL (D.A.coordinates (J (f z))))=restMassActualHarmonicSpatialForwardFromRaw D.m D.u := by
    funext z
    rw [D.coords,rest_mass_actual_true_harmonic_forward_spatial_from_raw,πf]
  rw [←eq]
  exact normOriginalRestDensitySpatialCL.contDiff.contDiffAt.comp x (c.comp x (J.toContinuousLinearMap.contDiff.contDiffAt.comp x s.contDiffAt))

def actualRecoverySelectedOriginalClock (H : ClassificationInput (M:=M) (S:=S))
    (c : H.actualOutsideOpen→ℝ) (x : SpaceModel) : ℝ := by
  classical
  exact if h : H.selectedEnd.ι x∈H.actualOutsideOpen then c ⟨H.selectedEnd.ι x,h⟩ else 0

theorem actual_recovery_any_smooth_physical_clock_has_its_true_selected_raw_read
    (H : ClassificationInput (M:=M) (S:=S)) (c : H.actualOutsideOpen→ℝ)
    (C : ContMDiff STModel RModel ∞ c) (k : H.FarLabel) :
    actualRecoverySelectedOriginalClock H c k.val=c (H.actualTailCut k).val ∧
      ContDiffAt ℝ ∞ (actualRecoverySelectedOriginalClock H c) k.val := by
  classical
  let A := H.actualOutsideOpen
  let f : M→ℝ := fun q=>if h:q∈A then c ⟨q,h⟩ else 0
  let a := (H.actualTailCut k).val
  have a0 : a.val=H.selectedEnd.ι k.val := H.actualTailCut_val k
  let I := H.selectedEnd.ι
  have same (w : A) : f w.val=c w := dite_eq_left w.property
  have fc : ContMDiffAt STModel RModel ∞ f a.val := by
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=RModel) (U:=A) (f:=f)).mp
    change ContMDiffAt STModel RModel ∞ (fun w : A=>f w.val) a
    rw [show (fun w : A=>f w.val)=c from funext same]
    exact C.contMDiffAt
  have ss : ContMDiffAt CutModel STModel ∞ I k.val :=
    H.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (H.beyond_original_radius.trans k.property))
  have eq : actualRecoverySelectedOriginalClock H c=f∘I := rfl
  constructor
  · change f (H.selectedEnd.ι k.val)=_
    rw [←a0]
    exact same a
  · rw [eq]
    have fc' : ContMDiffAt STModel RModel ∞ f (I k.val) := by
      change ContMDiffAt STModel RModel ∞ f (H.selectedEnd.ι k.val)
      rwa [←a0]
    exact contMDiffAt_iff_contDiffAt.mp (fc'.comp k.val ss)

#print axioms actual_recovery_true_original_selected_orbit_has_harmonic_address
#print axioms actual_recovery_same_original_harmonic_address_is_smooth_on_raw_tail
#print axioms actual_recovery_any_smooth_physical_clock_has_its_true_selected_raw_read
end
end EMClassification.Tod3.Recovery