import integration_tod3.RestActualPhysicalGraphNativeMetricCore
import integration_tod3.SpinActualPositiveOrthonormalFrame

/-! Positivity of the native metric of an actual spacelike section.
The needed tangent injection comes from the actual smooth coordinate
inverse, and the determinant is the square of the already verified
positive Cholesky coframe determinant. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

omit [IsManifold STModel ∞ M] in
theorem rest_mass_actual_same_native_gram_det_positive
    (s : SpaceModel→M) (B : MetricField M) (x : SpaceModel)
    (sym : ∀ u v,B (s x) u v=B (s x) v u)
    (pos : ∀ v : SpaceModel,v≠0→0<
      B (s x) (mfderiv NativeSpaceModel STModel s x v) (mfderiv NativeSpaceModel STModel s x v)) :
    0<(restMassActualNativeSpatialSectionPull s B x).det := by
  let G := restMassActualNativeSpatialSectionPull s B x
  let J : SpaceModel→L[ℝ]TVec (s x) := mfderiv NativeSpaceModel STModel s x
  have hSym (i j : Ix3) : G i j=G j i :=
    sym (J (endUnitAxis i)) (J (endUnitAxis j))
  have hPos (v : Tangent) (hv : v≠0) : 0<spinPhysicalQuadratic G v := by
    let w : SpaceModel := WithLp.toLp 2 v
    have w0 : w≠0 := fun h=>hv (funext (fun i=>congrArg (fun y : SpaceModel=>y i) h))
    let S₀ : Ix3→TVec (s x) := fun i=>v i • J (endUnitAxis i)
    have Ju : J w=∑ i : Ix3,S₀ i := by
      calc
        _=J (∑ i : Ix3,v i • endUnitAxis i) := congrArg J (sum_smul_endUnitAxis w).symm
        _=_ := by simp only [S₀,map_sum,map_smul]
    have E : B (s x) (J w) (J w)=spinPhysicalQuadratic G v := by
      unfold spinPhysicalQuadratic
      have L := map_sum (B (s x)) S₀ Finset.univ
      have M := congrArg (fun F : TVec (s x)→L[ℝ]ℝ=>F (∑ i : Ix3,S₀ i)) L
      rw [_root_.sum_apply] at M
      rw [Ju,M]
      apply Finset.sum_congr rfl
      intro i _
      change B (s x) (v i • J (endUnitAxis i)) (∑ j,S₀ j)=_
      rw [map_smul,_root_.smul_apply,map_sum,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change v i*(B (s x) (J (endUnitAxis i)) (v j • J (endUnitAxis j)))=_
      rw [map_smul,smul_eq_mul]
      change v i*(v j*(B (s x) (J (endUnitAxis i)) (J (endUnitAxis j))))=
        B (s x) (J (endUnitAxis i)) (J (endUnitAxis j))*v i*v j
      ring
    exact E ▸ pos w w0
  obtain ⟨Gram,det⟩ := actual_spin_coframe_gram_positive G hSym hPos
  change 0<G.det
  rw [←Gram,Matrix.det_mul,Matrix.det_transpose]
  exact mul_pos det det

variable [ChartedSpace SpaceModel Y]

theorem rest_mass_actual_native_coordinate_inverse_tangent_injective
    (p : OpenPartialHomeomorph Y SpaceModel) (x : SpaceModel) (hx : x∈p.target)
    (D : ContMDiffOn CutModel NativeSpaceModel ∞ p p.source)
    (I : ContMDiffOn NativeSpaceModel CutModel ∞ p.symm p.target) :
    Function.Injective (mfderiv NativeSpaceModel CutModel p.symm x) := by
  have he : p.symm x∈p.source := p.map_target hx
  have d := ((D _ he).contMDiffAt (p.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have i := ((I _ hx).contMDiffAt (p.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have read : (id : SpaceModel→SpaceModel)=ᶠ[𝓝 x](p ∘ p.symm) :=
    (p.open_target.eventually_mem hx).mono (fun y hy=>(p.right_inv hy).symm)
  have E := ((d.hasMFDerivAt.comp x i.hasMFDerivAt).congr_of_eventuallyEq read).mfderiv
  rw [mfderiv_id] at E
  let F := mfderiv NativeSpaceModel CutModel p.symm x
  let T : TangentSpace CutModel (p.symm x)→SpaceModel := fun y=>
    tangentSpaceCast NativeSpaceModel ((p ∘ p.symm) x) (id x) (mfderiv CutModel NativeSpaceModel p (p.symm x) y)
  have W (u : SpaceModel) : u=T (F u) := congrArg (fun L : SpaceModel→L[ℝ]SpaceModel=>L u) E
  intro u v eq
  exact (W u).trans ((congrArg T eq).trans (W v).symm)

omit [IsManifold STModel ∞ M] in
theorem rest_mass_actual_native_chart_det_positive_of_same_spacelike_graph
    (s : Y→M) (B : MetricField M) (p : OpenPartialHomeomorph Y SpaceModel) (x : SpaceModel) (hx : x∈p.target)
    (sC : ContMDiff CutModel STModel ∞ s)
    (D : ContMDiffOn CutModel NativeSpaceModel ∞ p p.source)
    (I : ContMDiffOn NativeSpaceModel CutModel ∞ p.symm p.target)
    (sym : ∀ q u v,B q u v=B q v u)
    (spacelike : ∀ q : Y,∀ u : TangentSpace CutModel q,u≠0→0<
      B (s q) (mfderiv CutModel STModel s q u) (mfderiv CutModel STModel s q u)) :
    0<(restMassActualNativeSpatialSectionPull (s ∘ p.symm) B x).det := by
  have Inj := rest_mass_actual_native_coordinate_inverse_tangent_injective p x hx D I
  have i := ((I x hx).contMDiffAt (p.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have d := (sC.contMDiffAt (x:=p.symm x)).mdifferentiableAt (by simp)
  apply rest_mass_actual_same_native_gram_det_positive (s ∘ p.symm) B x (sym _)
  intro v hv
  have n : mfderiv NativeSpaceModel CutModel p.symm x v≠0 := by
    intro h
    apply hv
    exact Inj (h.trans ((mfderiv NativeSpaceModel CutModel p.symm x).map_zero).symm)
  rw [mfderiv_comp x d i]
  exact spacelike _ _ n

#print axioms rest_mass_actual_same_native_gram_det_positive
#print axioms rest_mass_actual_native_coordinate_inverse_tangent_injective
#print axioms rest_mass_actual_native_chart_det_positive_of_same_spacelike_graph
end
end EMClassification.Tod3.RestHarmonic
