import integration_tod3.RestActualPhysicalGraphNativeMetricPositive

/-! The physical spatial Gram quadratic is the norm of the actual
graph tangent. This is the positivity input to the true maximal
foliation, rather than an abstract positive matrix supplied in advance. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M]

theorem rest_mass_actual_native_gram_true_quadratic_reads_same_vector
    (s : SpaceModel→M) (B : MetricField M) (x : SpaceModel) (u : Ix3→ℝ) :
    let v := (WithLp.toLp 2 u : SpaceModel)
    let J := mfderiv NativeSpaceModel STModel s x
    spinPhysicalQuadratic (restMassActualNativeSpatialSectionPull s B x) u=
      B (s x) (J v) (J v) := by
  let v : SpaceModel := WithLp.toLp 2 u
  let J : SpaceModel→L[ℝ]TVec (s x) := mfderiv NativeSpaceModel STModel s x
  let K : Ix3→TVec (s x) := fun i=>u i • J (endUnitAxis i)
  have Ju : J v=∑ i : Ix3,K i := by
    calc
      _=J (∑ i : Ix3,u i • endUnitAxis i) := congrArg J (sum_smul_endUnitAxis v).symm
      _=_ := by simp only [K,map_sum,map_smul]
  change spinPhysicalQuadratic (restMassActualNativeSpatialSectionPull s B x) u=
    B (s x) (J v) (J v)
  symm
  unfold spinPhysicalQuadratic
  have L := map_sum (B (s x)) K Finset.univ
  have E := congrArg (fun F : TVec (s x)→L[ℝ]ℝ=>F (∑ i : Ix3,K i)) L
  rw [_root_.sum_apply] at E
  rw [Ju,E]
  apply Finset.sum_congr rfl
  intro i _
  change B (s x) (u i • J (endUnitAxis i)) (∑ j,K j)=_
  rw [map_smul,_root_.smul_apply,map_sum,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change u i*(B (s x) (J (endUnitAxis i)) (u j • J (endUnitAxis j)))=_
  rw [map_smul,smul_eq_mul]
  change u i*(u j*(B (s x) (J (endUnitAxis i)) (J (endUnitAxis j))))=
    B (s x) (J (endUnitAxis i)) (J (endUnitAxis j))*u i*u j
  ring

variable [ChartedSpace SpaceModel Y]

theorem rest_mass_actual_native_chart_true_gram_positive_of_spacelike
    (s : Y→M) (B : MetricField M)
    (e : OpenPartialHomeomorph Y SpaceModel) (x : SpaceModel) (hx : x∈e.target)
    (D : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (I : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (sC : ContMDiff CutModel STModel ∞ s)
    (sp : ∀ q (u : TangentSpace CutModel q),u≠0→
      0<B (s q) (mfderiv CutModel STModel s q u) (mfderiv CutModel STModel s q u))
    (u : Ix3→ℝ) (u0 : u≠0) :
    0<spinPhysicalQuadratic (restMassActualNativeSpatialSectionPull (s ∘ e.symm) B x) u := by
  let v : SpaceModel := WithLp.toLp 2 u
  let p : SpaceModel→Y := e.symm
  have v0 : v≠0 := fun h=>u0 (funext (fun i=>congrArg (fun y : SpaceModel=>y i) h))
  have pI : Function.Injective (mfderiv NativeSpaceModel CutModel p x) :=
    rest_mass_actual_native_coordinate_inverse_tangent_injective e x hx D I
  have pv : mfderiv NativeSpaceModel CutModel p x v≠0 := by
    intro h
    exact v0 (pI (h.trans ((mfderiv NativeSpaceModel CutModel p x).map_zero).symm))
  have eD : MDifferentiableAt NativeSpaceModel CutModel p x :=
    ((I x hx).contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have sd : MDifferentiableAt CutModel STModel s (p x) :=
    (sC.contMDiffAt (x:=p x)).mdifferentiableAt (by simp)
  have T := rest_mass_actual_native_gram_true_quadratic_reads_same_vector (s ∘ p) B x u
  change 0<spinPhysicalQuadratic (restMassActualNativeSpatialSectionPull (s ∘ p) B x) u
  rw [T]
  change 0<B (s (p x)) (mfderiv NativeSpaceModel STModel (s ∘ p) x v)
    (mfderiv NativeSpaceModel STModel (s ∘ p) x v)
  rw [mfderiv_comp x sd eD]
  exact sp (p x) _ pv

#print axioms rest_mass_actual_native_gram_true_quadratic_reads_same_vector
#print axioms rest_mass_actual_native_chart_true_gram_positive_of_spacelike
end
end EMClassification.Tod3.RestHarmonic
