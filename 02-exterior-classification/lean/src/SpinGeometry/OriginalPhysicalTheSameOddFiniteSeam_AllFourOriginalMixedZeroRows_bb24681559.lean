import TOD4_GRAPH_FACE_ACTUAL_SAME_INDUCED_METRIC_REFLECTION
import C30RTod6SamePhysicalFiniteFaceFourMixedForms

/-! The angular tangent at the zero of the same odd finite graph is
exactly the kernel of its written radial covector. Transferring it
through the actual regular-to-null axes does not change the physical
mixed-zero statement for the four original two-forms. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford ChartCovariance EMClassification.C30RSeatEnds
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

private theorem actual_odd_finite_graph_spatial_reflection_fixes_every_zero_radial_vector
    (v : SpaceModel) (zero : v 0=0) : actualGraphFaceReflect v=v := by
  apply PiLp.ext
  intro i
  rw [actualGraphFaceReflect_slot]
  by_cases iv : i=0
  · rw [iv,zero,mul_zero]
  · simp [actualGraphFaceSign,iv]

theorem the_actual_odd_finite_height_has_zero_tangential_derivative_and_its_original_graph_writes_each_seam_tangent_on_the_two_unchanged_angular_axes
    (w : SpaceModel→ℝ) (x : SpaceModel) (xz : x 0=0)
    (odd : ∀ z,w (actualGraphFaceReflect z)= -w z)
    (d : DifferentiableAt ℝ w x) (v : SpaceModel) (vz : v 0=0) :
    fderiv ℝ w x v=0 ∧ fderiv ℝ (actualStationaryGraphWrittenInclusion w) x v=
      actualAxisRepack.symm (0,v) := by
  let R := actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap
  have xp : R x=x := actual_odd_finite_graph_spatial_reflection_fixes_every_zero_radial_vector x xz
  have vp : R v=v := actual_odd_finite_graph_spatial_reflection_fixes_every_zero_radial_vector v vz
  have dd : DifferentiableAt ℝ w (R x) := xp.symm ▸ d
  have C := (dd.hasFDerivAt.comp x R.hasFDerivAt).fderiv
  have E : w ∘ R=ᶠ[𝓝 x] (fun z=> -w z) := Filter.Eventually.of_forall odd
  have D : (fderiv ℝ w x).comp R= -(fderiv ℝ w x) := by
    have h := C.symm.trans (E.fderiv_eq.trans d.hasFDerivAt.neg.fderiv)
    rwa [xp] at h
  have h := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L v) D
  change fderiv ℝ w x (R v)= -(fderiv ℝ w x v) at h
  rw [vp] at h
  have hv : fderiv ℝ w x v=0 := by linarith only [h]
  exact ⟨hv,by rw [actualStationaryGraph_written_tangent w x v d,hv]⟩

theorem the_same_odd_finite_graph_in_its_true_regular_to_null_axes_gives_the_exact_angular_screen_as_the_image_of_its_own_radial_kernel
    (w : SpaceModel→ℝ) (x : SpaceModel) (xz : x 0=0)
    (odd : ∀ z,w (actualGraphFaceReflect z)= -w z) (d : DifferentiableAt ℝ w x)
    (Q : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (same : ∀ v : SpaceTimeModel,(Q v 0=0 ∧ Q v 1=0)↔(v 0=0∧v 1=0))
    (ℓ : SpaceModel→L[ℝ]ℝ) (radial : ∀ u,ℓ u=0↔u 0=0) :
    let J := Q.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x)
    ∀ v : SpaceTimeModel,v∈ℓ.ker.map J.toLinearMap↔(v 0=0∧v 1=0) := by
  intro J v
  constructor
  · rintro ⟨u,ku,rfl⟩
    have uz : u 0=0 := (radial u).mp ku
    have step := (the_actual_odd_finite_height_has_zero_tangential_derivative_and_its_original_graph_writes_each_seam_tangent_on_the_two_unchanged_angular_axes
      w x xz odd d u uz).2
    change Q (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x u) 0=0 ∧
      Q (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x u) 1=0
    rw [step]
    apply (same _).mpr
    exact ⟨rfl,uz⟩
  · intro ang
    let a := Q.symm v
    have ang' : a 0=0 ∧ a 1=0 := (same a).mp (by
      change Q (Q.symm v) 0=0∧Q (Q.symm v) 1=0
      rwa [Q.apply_symm_apply])
    let u := (actualAxisRepack a).2
    have uz : u 0=0 := ang'.2
    refine ⟨u,(radial u).mpr uz,?_⟩
    have step := (the_actual_odd_finite_height_has_zero_tangential_derivative_and_its_original_graph_writes_each_seam_tangent_on_the_two_unchanged_angular_axes
      w x xz odd d u uz).2
    have pa : (0,u)=actualAxisRepack a := Prod.ext ang'.1.symm rfl
    change Q (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x u)=v
    rw [step,pa,actualAxisRepack.symm_apply_apply]
    exact Q.apply_symm_apply v

theorem the_original_four_zero_rows_apply_to_the_full_physical_orthogonal_complement_of_that_exact_angular_tangent_plane
    (g F K : Cov2) (p : SpaceTimeModel) (phase : ℝ) (hand : phase=1∨phase= -1)
    (block : c30rTod6ActualTensorIsSplit (g p))
    (pos : ∀ a : SpaceTimeModel,a 0=0→a 1=0→a≠0→0<chartB g p a a)
    (four : c30rTod6PhysicalEndMixedRows g F K p)
    (S : Submodule ℝ SpaceTimeModel) (screen : ∀ v : SpaceTimeModel,v∈S↔(v 0=0∧v 1=0)) :
    ∀ n v : SpaceTimeModel,(∀ a∈S,chartB g p n a=0)→v∈S→
      chartB F p n v=0 ∧ chartB (writtenFixedHodge g F phase) p n v=0 ∧
      chartB K p n v=0 ∧ chartB (writtenFixedHodge g K phase) p n v=0 := by
  intro n v orth hv
  let u : SpaceTimeModel := WithLp.toLp 2 (![0,0,n 2,n 3] : Ix4→ℝ)
  have u0 : u 0=0 := rfl
  have u1 : u 1=0 := rfl
  have u2 : u 2=n 2 := rfl
  have u3 : u 3=n 3 := rfl
  have us : u∈S := (screen u).mpr ⟨u0,u1⟩
  have E (i j : Ix4) (si : actualGraphFaceMetricSign i= -1)
      (sj : actualGraphFaceMetricSign j=1) : g p i j=0 := by
    have h := block i j
    rw [si,sj] at h
    linarith only [h]
  have H : chartB g p n u=chartB g p u u := by
    rw [chartB_eval,chartB_eval]
    simp [Fin.sum_univ_four,u0,u1,u2,u3,E 0 2 rfl rfl,E 0 3 rfl rfl,E 1 2 rfl rfl,E 1 3 rfl rfl]
  have zero : u=0 := by
    by_contra h
    exact (pos u u0 u1 h).ne' (H.symm.trans (orth u us))
  have n2 : n 2=0 := u2.symm.trans (congrArg (fun z : SpaceTimeModel=>z 2) zero)
  have n3 : n 3=0 := u3.symm.trans (congrArg (fun z : SpaceTimeModel=>z 3) zero)
  exact four phase hand n v n2 n3 ((screen v).mp hv).1 ((screen v).mp hv).2

#print axioms the_actual_odd_finite_height_has_zero_tangential_derivative_and_its_original_graph_writes_each_seam_tangent_on_the_two_unchanged_angular_axes
#print axioms the_same_odd_finite_graph_in_its_true_regular_to_null_axes_gives_the_exact_angular_screen_as_the_image_of_its_own_radial_kernel
#print axioms the_original_four_zero_rows_apply_to_the_full_physical_orthogonal_complement_of_that_exact_angular_tangent_plane
end
end EMClassification.Tod3.SpinEnd
