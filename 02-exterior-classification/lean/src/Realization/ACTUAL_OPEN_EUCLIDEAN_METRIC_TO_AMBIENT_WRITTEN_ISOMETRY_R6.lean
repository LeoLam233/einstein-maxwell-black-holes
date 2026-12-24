import TOD2_REALIZATION_ACTUAL_SOURCE_SUBTYPE_TRUE_WRITTEN_INVERSE_R4
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2

/-! A genuine native Euclidean open manifold maps its original
metric, differential and connection to the ambient receiving chart.
The chart at the physical image is not assumed to be the native one. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

theorem original_open_Euclidean_embedding_to_ambient_written_isometry
    (U:Opens E) (f:U→M) (F:ContMDiff STModel STModel ∞ f)
    (G:MetricField M) (A:Cov2) (J:U→E≃L[ℝ]E)
    (DJ:∀z,(J z).toContinuousLinearMap=mfderiv STModel STModel f z)
    (H:∀z u v,G (f z) (J z u) (J z v)=chartB A z.val u v)
    (x:U) :
    let p:=f x
    let a:=extChartAt STModel x
    let e:=extChartAt STModel p
    let W:=e∘f∘a.symm
    ContDiffAt ℝ ∞ W x.val∧W x.val=e p∧
    WrittenIsometryAt A (coordTensor G p) W x.val∧
    (∀u:E,fderiv ℝ W x.val u=chartForward p p (J x u))∧
    Surjective (fderiv ℝ W x.val) := by
  intro p a e W
  have h : f x∈e.source:=mem_extChartAt_source p
  obtain ⟨S,Val,D⟩:=actual_open_model_map_in_true_receiving_chart_has_exact_written_derivative U f x p F h
  have Dz (u:E) : fderiv ℝ W x.val u=chartForward p p (J x u):=by
    rw [D,←DJ]
    rfl
  have X : x.val∈a.target:=show a x∈a.target from a.map_source (mem_extChartAt_source x)
  have X₀ : a.symm x.val=x:=a.left_inv (mem_extChartAt_source x)
  have C : ContinuousAt (f∘a.symm) x.val:=by
    have B:= (contMDiffOn_extChartAt_symm (n:=∞) x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds X)
    exact (F.continuous.continuousAt.comp B.continuousAt)
  have nearby : ∀ᶠ y in 𝓝 x.val, f (a.symm y)∈e.source:=by
    apply C.eventually
    change e.source∈𝓝 (f (a.symm x.val))
    rw [X₀]
    exact (isOpen_extChartAt_source p).mem_nhds h
  have I : WrittenIsometryAt A (coordTensor G p) W x.val:=by
    refine ⟨S.of_le (by simp),?_⟩
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds X,nearby] with y Y Q
    intro u v
    let z:=a.symm y
    have Z:z.val=y:=(actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U x y Y u).1
    have da : MDifferentiableAt STModel STModel a.symm y:=
      ((contMDiffOn_extChartAt_symm (n:=∞) x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds Y)).mdifferentiableAt (by simp)
    have df : MDifferentiableAt STModel STModel f z:=F.contMDiffAt.mdifferentiableAt (by simp)
    have de : MDifferentiableAt STModel STModel e (f z):=
      ((contMDiffOn_extChartAt (I:=STModel) (n:=∞) (x:=p)).contMDiffAt
        (by rw [←extChartAt_source (I:=STModel) p]; exact extChartAt_source_mem_nhds' Q)).mdifferentiableAt (by simp)
    have dy (w:E):fderiv ℝ W y w=chartForward p (f z) (J z w):=by
      rw [←mfderiv_eq_fderiv]
      change (mfderiv STModel STModel (e∘(f∘a.symm)) y w:E)=_
      have E₀: (show E from mfderiv STModel STModel a.symm y w)=w:=
        (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U x y Y w).2
      have D₀ : (mfderiv STModel STModel (f∘a.symm) y w:E)=J z w:=
        (mfderiv_comp_apply y df da w).trans
          ((congrArg (fun v:E=>(mfderiv STModel STModel f z v:E)) E₀).trans
            (congrArg (fun T:E→L[ℝ]E=>T w) (DJ z)).symm)
      exact (mfderiv_comp_apply y de (df.comp y da) w).trans
        (congrArg (fun u:E=>(chartForward p (f z) u:E)) D₀)
    change chartB (coordTensor G p) (e (f z)) (fderiv ℝ W y u) (fderiv ℝ W y v)=chartB A y u v
    rw [dy,dy]
    have T₀:=chartB_read_at_source G p (f z) Q (chartForward p (f z) (J z u)) (chartForward p (f z) (J z v))
    exact T₀.trans ((congrArg₂ (fun u v:E=>G (f z) u v)
      (chartBackward_forward p (f z) Q (J z u)) (chartBackward_forward p (f z) Q (J z v))).trans
      (Z ▸ H z u v))
  refine ⟨S,Val,I,Dz,?_⟩
  intro v
  let q:=chartBackward p p v
  let u:=(J x).symm q
  have A₀:J x u=q:=(J x).apply_symm_apply q
  exact ⟨u,(Dz u).trans ((congrArg (chartForward p p) A₀).trans (chartForward_backward p p h v))⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_open_Euclidean_embedding_to_ambient_written_isometry
