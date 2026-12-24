import integration_tod3.RecoveryActualNativePublishedMPFieldsReadOneRecoveredCoulombPotential
import integration_tod3.RecoveryActualConstructedGlobalChartHasTrueNativeGeneratorAndCoframe

/-! Literal inverse on physical tangents, including the genuine
duality angle. The date/space coframe and scalar derivative on the
original manifold below are taken against its own native charts;
no star or model field matching predicate is an input. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic MPCenters ConverseGlue SpinClifford Tod4.LeviTable
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000

def actualRecoveryStaticMagneticWedge (V : SpaceModel→ℝ) (y a b : SpaceModel) : ℝ :=
  -(normCutSpatialPartial V y 0*(a 1*b 2-a 2*b 1)+normCutSpatialPartial V y 1*(a 2*b 0-a 0*b 2)+
    normCutSpatialPartial V y 2*(a 0*b 1-a 1*b 0))

theorem actual_recovery_static_original_magnetic_wedge_on_arbitrary_four_velocities
    (V : SpaceModel→ℝ) (z u v : SpaceTimeModel) :
    matrixBilinear (actualSpatialPotentialFluxTwo V z) u v=
      actualRecoveryStaticMagneticWedge V (actualSingleCoulombSpatialProjection z)
      (actualSingleCoulombSpatialProjection u) (actualSingleCoulombSpatialProjection v) := by
  let k := fun i=>normCutSpatialPartial V (actualSingleCoulombSpatialProjection z) i
  let K : FourMatrix := !![0,0,0,0;0,0,-k 2,k 1;0,k 2,0,-k 0;0,-k 1,k 0,0]
  have M : mpStaticFluxNativeDual k=K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K,mpStaticFluxNativeDual,Fin.sum_univ_three,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,
        eps1203,eps1302,eps2103,eps2301,eps3102,eps3201]
  change matrixBilinear (mpStaticFluxNativeDual k) u v =
    -(k 0*(u 2*v 3-u 3*v 2)+k 1*(u 3*v 1-u 1*v 3)+k 2*(u 1*v 2-u 2*v 1))
  rw [M]
  simp [matrixBilinear,K,Fin.sum_univ_four]
  ring

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_original_static_field_inverse_gives_exact_published_match
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : NNReal) (p1 : p<1) (lip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u))
    {k : ℕ} (P : MPCenters k) (θ : ℝ) (C : ChartDiffeo H.outside (MPregion P))
    (line : ∀x∈H.outside,∀t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/D.a⁻¹) • eAxis 0) :
    let Y := actualSingleCoulombSpatialProjection ∘ C.toFun
    let T := fun x=>C.toFun x 0
    let V := P.mpActualSameEuclideanHarmonicDeviation
    let U := fun x=>1+V (Y x)
    (∀x∈H.outside,∀ a b:TVec x,
      let dt : TVec x→L[ℝ]ℝ := mfderiv STModel RModel T x
      let dY : TVec x→L[ℝ]SpaceModel := mfderiv STModel NativeSpaceModel Y x
      let dQ : TVec x→L[ℝ]ℝ := mfderiv STModel RModel (fun w=>(U w)⁻¹) x
      H.g x a b= -((U x)^2)⁻¹*(dt a)*(dt b)+(U x)^2*(∑i:Ix3,(dY a:SpaceModel) i*(dY b:SpaceModel) i) ∧
      H.F x a b=Real.cos θ*(dQ a*dt b-dQ b*dt a)+Real.sin θ*actualRecoveryStaticMagneticWedge V (Y x) (dY a) (dY b)) →
    MatchesMPInAt H P D.a⁻¹ θ C := by
  intro Y T V U fields
  have N := actual_recovery_original_ADM_chart_produces_normalizesAtEnd_on_all_raw_spheres H τ D p p1 lip
  refine ⟨N,?_⟩
  intro x hx
  let z := C.toFun x
  let π := actualSingleCoulombSpatialProjection
  let J : TVec x→L[ℝ]SpaceTimeModel := mfderiv STModel STModel C.toFun x
  let q := fun w:SpaceTimeModel=>(1+V (π w))⁻¹
  let dt : TVec x→L[ℝ]ℝ := mfderiv STModel RModel T x
  let dY : TVec x→L[ℝ]SpaceModel := mfderiv STModel NativeSpaceModel Y x
  let dQ : TVec x→L[ℝ]ℝ := mfderiv STModel RModel (fun w=>(U w)⁻¹) x
  obtain ⟨qc,g,Q,B⟩ := actual_recovery_published_MP_tensors_read_one_genuine_punctured_scalar P z (C.mapsTo hx)
  obtain ⟨clock,space⟩ := actual_recovery_genuine_chart_native_clock_and_space_differentials H C x hx
  have cs := ((C.smooth _ hx).contMDiffAt (H.actualOutside_isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have qs : MDifferentiableAt STModel RModel q z :=
    (contMDiffAt_iff_contDiffAt.mpr qc).mdifferentiableAt (by simp)
  have qj (a:TVec x) : dQ a=fderiv ℝ q z (J a) := by
    change mfderiv STModel RModel (q ∘ C.toFun) x a=_
    rw [mfderiv_comp x qs cs,mfderiv_eq_fderiv]
    rfl
  have t (a:TVec x) : dt a=(J a:SpaceTimeModel) 0 := clock a
  have s (a:TVec x) : (dY a:SpaceModel)=π (J a) := space a
  refine ⟨actual_recovery_smooth_constructed_stationary_chart_sends_true_generator H C D.a⁻¹ (inv_pos.mpr D.a0) line x hx,?_,?_⟩
  · intro a b
    change H.g x a b=matrixBilinear (MPmatrix P false z) (J a) (J b)
    rw [g (J a) (J b)]
    have f := (fields x hx a b).1
    change H.g x a b= -((U x)^2)⁻¹*(dt a)*(dt b)+(U x)^2*(∑i:Ix3,(dY a:SpaceModel) i*(dY b:SpaceModel) i) at f
    rw [t,t,s,s] at f
    exact f
  · intro a b
    change H.F x a b=Real.cos θ*matrixBilinear (MPmatrix P true z) (J a) (J b)+Real.sin θ*matrixBilinear (hodgeTwo (MPmatrix P false) (MPmatrix P true) z) (J a) (J b)
    rw [Q (J a) (J b),B,actual_recovery_static_original_magnetic_wedge_on_arbitrary_four_velocities]
    have f := (fields x hx a b).2
    change H.F x a b=Real.cos θ*(dQ a*dt b-dQ b*dt a)+Real.sin θ*actualRecoveryStaticMagneticWedge V (Y x) (dY a) (dY b) at f
    rw [t,t,s,s,qj,qj] at f
    exact f

#print axioms actual_recovery_static_original_magnetic_wedge_on_arbitrary_four_velocities
#print axioms actual_recovery_original_static_field_inverse_gives_exact_published_match
end
end EMClassification.Tod3.Recovery