import C30RSeatSpin.OriginalPhysicalTheActualFinalSectionRechartsItsSameMetricBothTwoFormsAndKillingShiftOntoEachTrueScaledEnd
import integration_tod3.SpinActualTheSeparatePhysicalAnnularCoordinateCarriesTheSameMetricAndOrientationInEveryNativeStar

/-! Invert the true chart transition on the genuine positive open
overlap. This writes the original Gauss two-forms and one-form in
the receiving chart directly from the signed local extensions.
It is the direction needed to register the actual inward currents. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic Recovery ChartCovariance SpinObstruction
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
  {C : ActualSpatialMetricAtlas Q} {D : Set M}

theorem the_original_receiving_Gauss_form_and_shift_are_in_the_true_inverse_direction_the_same_finite_positive_physical_fields
    (P : RestActualNativeSection C D)
    (k : OpenPartialHomeomorph Q SpaceModel) (p x : Q)
    (xk : x∈k.source) (xp : x∈(C.chart p).source)
    (kf : ContMDiffOn CutModel NativeSpaceModel ∞ k k.source)
    (kb : ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target)
    (pf : ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source)
    (pb : ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) :
    let c := C.chart p
    let z := k x
    let y := c x
    let L := actualSpatialJacobian (k ∘ c.symm) y
    (∀ B : MetricField M,P.nativeForm B p y=
      L.transpose*restMassActualNativeSpatialSectionPull (P.lift ∘ k.symm) B z*L) ∧
    ∀ b : (m:M)→TVec m→L[ℝ]ℝ,
      knActualNativeSectionOneForm P b p y=L.transpose *ᵥ (fun i : Ix3=>
        b ((P.lift ∘ k.symm) z)
          (mfderiv NativeSpaceModel STModel (P.lift ∘ k.symm) z (endUnitAxis i))) := by
  intro c z y L
  let R := actualSpatialJacobian (c ∘ k.symm) z
  obtain ⟨fw,form,one⟩ := one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
    P k p x xk xp kb pf
  have yt : y∈c.target := c.map_source xp
  have kf₀ : ContMDiffAt CutModel NativeSpaceModel ∞ k (c.symm y) := by
    change ContMDiffAt CutModel NativeSpaceModel ∞ k (c.symm (c x))
    rw [c.left_inv xp]
    exact kf.contMDiffAt (k.open_source.mem_nhds xk)
  have bc : ContDiffAt ℝ ∞ (k ∘ c.symm) y :=
    contMDiffAt_iff_contDiffAt.mp (kf₀.comp y (pb.contMDiffAt (c.open_target.mem_nhds yt)))
  have RL : R*L=1 :=
    (actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians k c x xk xp
      (fw.differentiableAt (by simp)) (bc.differentiableAt (by simp))).2
  refine ⟨?_,?_⟩
  · intro B
    have h : restMassActualNativeSpatialSectionPull (P.lift ∘ k.symm) B z=
        R.transpose*P.nativeForm B p y*R := form B
    rw [h]
    calc
      _=(R*L).transpose*P.nativeForm B p y*(R*L) := by rw [RL,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
      _=_ := by rw [Matrix.transpose_mul]; noncomm_ring
  · intro b
    have h := one b
    change (fun i : Ix3=>b ((P.lift ∘ k.symm) z)
        (mfderiv NativeSpaceModel STModel (P.lift ∘ k.symm) z (endUnitAxis i)))=
      R.transpose *ᵥ knActualNativeSectionOneForm P b p y at h
    rw [h,Matrix.mulVec_mulVec,←Matrix.transpose_mul,RL,Matrix.transpose_one,Matrix.one_mulVec]

#print axioms the_original_receiving_Gauss_form_and_shift_are_in_the_true_inverse_direction_the_same_finite_positive_physical_fields
end
end EMClassification.Tod3.C30RSeatFlux
