import MODEL_FOUNDATION_R3
import STATIONARY_WRITTEN_CHART_CORE_R3
import GEODESIC_ACTUAL_NORMAL_ENERGY

/-! The orientation cocycle uses the simultaneous actual chart
derivatives of MODEL_FOUNDATION_R3, not chosen signs extracted from
the electromagnetic field. -/
namespace EMClassification.Tod4
open Filter Set Function
open scoped Manifold Topology BigOperators
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

def actualTransitionJacobian (p q y : M) : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  fderiv ℝ (f ∘ e.symm) (e y)

theorem actualTransitionJacobian_eval {p q y : M}
    (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) (u : SpaceTimeModel) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    actualTransitionJacobian p q y u =
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) f y
        (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e y) u) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  have hz : e y ∈ e.target := e.map_source hp
  have hq' : id (e.symm (e y)) ∈ (chartAt SpaceTimeModel q).source := by
    simpa only [id_eq,e.left_inv hp,extChartAt_source,f] using hq
  have hM : MDifferentiableAt STModel STModel (id : M → M) (e.symm (e y)) :=
    mdifferentiableAt_id
  have hc := writtenChart_actual_chain (id : M → M) p q (e y) u hz hM hq'
  change (mfderiv 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) (f ∘ e.symm) (e y)
      u : SpaceTimeModel) =
    mfderiv STModel 𝓘(ℝ,SpaceTimeModel) f (e.symm (e y))
      (mfderiv STModel STModel (id : M → M) (e.symm (e y))
        (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e y) u)) at hc
  rw [mfderiv_eq_fderiv, mfderiv_id, ContinuousLinearMap.id_apply, e.left_inv hp] at hc
  exact hc

theorem actualTransitionJacobian_comp {p q r y : M}
    (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source)
    (hr : y ∈ (extChartAt STModel r).source) :
    (actualTransitionJacobian q r y).comp (actualTransitionJacobian p q y) =
      actualTransitionJacobian p r y := by
  apply ContinuousLinearMap.ext
  intro u
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let g := extChartAt STModel r
  let W : TVec y := mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e y) u
  let Uf : TVec y →L[ℝ] SpaceTimeModel := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) f y
  let Vf : SpaceTimeModel →L[ℝ] TVec y := mfderiv 𝓘(ℝ,SpaceTimeModel) STModel f.symm (f y)
  let Ug : TVec y →L[ℝ] SpaceTimeModel := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) g y
  have hW : actualTransitionJacobian p q y u = Uf W := actualTransitionJacobian_eval hp hq u
  have hInv : Vf (Uf W) = W := physicalTangent_chart_right_inverse_at_source q y hq W
  change actualTransitionJacobian q r y (actualTransitionJacobian p q y u) = _
  calc
    _ = Ug (Vf (actualTransitionJacobian p q y u)) :=
      actualTransitionJacobian_eval hq hr _
    _ = Ug (Vf (Uf W)) := congrArg (fun z : SpaceTimeModel => Ug (Vf z)) hW
    _ = Ug W := congrArg (fun w : TVec y => Ug w) hInv
    _ = _ := (actualTransitionJacobian_eval hp hr u).symm

omit [IsManifold STModel 1 M] in
theorem actualTransitionJacobian_self {p y : M}
    (hp : y ∈ (extChartAt STModel p).source) :
    actualTransitionJacobian p p y = ContinuousLinearMap.id ℝ SpaceTimeModel := by
  let e := extChartAt STModel p
  have he : e ∘ e.symm =ᶠ[𝓝 (e y)] (id : SpaceTimeModel → SpaceTimeModel) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds (e.map_source hp)] with z hz
    exact e.right_inv hz
  exact he.fderiv_eq.trans fderiv_id

def writtenCoordMatrix (J : SpaceTimeModel →L[ℝ] SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  fun i j => J (eAxis j) i

theorem writtenCoordMatrix_id :
    writtenCoordMatrix (ContinuousLinearMap.id ℝ SpaceTimeModel) = 1 := by
  ext i j
  change (if i = j then 1 else 0) = _
  rw [Matrix.one_apply]

theorem writtenCoordMatrix_mul (J K : SpaceTimeModel →L[ℝ] SpaceTimeModel) :
    writtenCoordMatrix (J.comp K) = writtenCoordMatrix J * writtenCoordMatrix K := by
  ext i j
  let E := (axisRead i).comp J
  change E (K (eAxis j)) = ∑ a : Ix4, J (eAxis a) i * K (eAxis j) a
  calc
    _ = E (∑ a : Ix4, K (eAxis j) a • eAxis a) :=
      congrArg E (sum_smul_eAxis (K (eAxis j))).symm
    _ = _ := by
      simp only [map_sum,map_smul,smul_eq_mul,E,ContinuousLinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro a _
      exact mul_comm _ _

theorem actualOrientationTransition_comp {p q r y : M}
    (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source)
    (hr : y ∈ (extChartAt STModel r).source) :
    orientationTransitionDet p r y =
      orientationTransitionDet q r y * orientationTransitionDet p q y := by
  change (writtenCoordMatrix (actualTransitionJacobian p r y)).det =
    (writtenCoordMatrix (actualTransitionJacobian q r y)).det *
      (writtenCoordMatrix (actualTransitionJacobian p q y)).det
  rw [←actualTransitionJacobian_comp hp hq hr, writtenCoordMatrix_mul, Matrix.det_mul]

theorem actualOrientationTransition_nonzero {p q y : M}
    (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) :
    orientationTransitionDet p q y ≠ 0 := by
  intro h
  have hc := actualOrientationTransition_comp hp hq hp
  rw [h,mul_zero] at hc
  change (writtenCoordMatrix (actualTransitionJacobian p p y)).det = 0 at hc
  rw [actualTransitionJacobian_self hp, writtenCoordMatrix_id, Matrix.det_one] at hc
  exact one_ne_zero hc

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualTransitionJacobian_eval
#print axioms EMClassification.Tod4.actualTransitionJacobian_comp
#print axioms EMClassification.Tod4.actualTransitionJacobian_self
#print axioms EMClassification.Tod4.writtenCoordMatrix_mul
#print axioms EMClassification.Tod4.actualOrientationTransition_comp
#print axioms EMClassification.Tod4.actualOrientationTransition_nonzero
