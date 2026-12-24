import TOD4_GRAPH_ACTUAL_TILTED_TRUE_NATIVE_NORMAL_CHART_R7
import TOD4_GRAPH_ACTUAL_NATIVE_NORMAL_QUADRATIC_LOCAL_DIFFEOMORPHISM
import TOD4_GRAPH_ACTUAL_TRUE_NATIVE_H_K_RECHART

/-! An actual quadratic change gives the normal first jet of
the induced metric on an honest common receiving window.
Its nondegenerate determinant is read from that same h pull,
not assumed independently of the graph geometry. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_native_normal_geometric_window_preserves_same_induced_chart
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel) (O : Set SpaceModel)
    (Oo : IsOpen O) (X : x∈O) (jC : ContDiffOn ℝ ∞ j O)
    (Q : MetricJetAt G (j x)) (M : MetricConnectionAt G (j x))
    (N : chartB G (j x) (n x) (n x)= -1)
    (Ot : ∀ v,chartB G (j x) (n x) (fderiv ℝ j x v)=0)
    (ng : ∀ v,(∀ w,chartB G (j x) w v=0)→v=0)
    (P : ∀ a : Tangent,a≠0→0<spinPhysicalQuadratic (actualGraphImmersionNativeH G j x) a) :
    ∃ F : SpaceModel→SpaceModel,ContDiff ℝ ∞ F ∧ F 0=x ∧
      actualGraphImmersionNativeH G (j∘F) 0=1 ∧
      (∀ i k v,fderiv ℝ (fun y=>actualGraphImmersionNativeH G (j∘F) y i k) 0 v=0) ∧
      ∀ᶠ y in 𝓝 (0:SpaceModel),F y∈O ∧ (actualSpatialJacobian F y).det≠0 := by
  have JC : ContDiffAt ℝ (1+1) j x := (jC.contDiffAt (Oo.mem_nhds X)).of_le (by simp)
  obtain ⟨I,hI⟩ := actualGraph_true_normal_rechart_has_actual_induced_metric_zero_jet G j n x Q M JC N Ot ng P
  let Γ := actualGraphNativeBundledGamma G j x
  let F := actualHorizontalNormalCoordinate x I Γ
  let h : SpatialCov2 := fun y i k=>actualGraphNativeInducedMetricCLM G j (F y)
    (fderiv ℝ F y (endUnitAxis i)) (fderiv ℝ F y (endUnitAxis k))
  have a : F 0=x := hI.1
  have h₀ : h 0=1 := hI.2.2.1
  have h'₀ : ∀ i k v,fderiv ℝ (fun y=>h y i k) 0 v=0 := hI.2.2.2
  have FC : ContDiff ℝ ∞ F := actualGraph_actual_quadratic_normal_map_smooth x I Γ
  have soon : ∀ᶠ y in 𝓝 (0:SpaceModel),F y∈O :=
    (FC.continuous.continuousAt (x:=0)).eventually (Oo.eventually_mem (a.symm ▸ X))
  have same : actualGraphImmersionNativeH G (j∘F)=ᶠ[𝓝 (0:SpaceModel)]h := by
    filter_upwards [soon] with y Y
    have jD := (jC.contDiffAt (Oo.mem_nhds Y)).differentiableAt (by simp)
    have fD := FC.differentiable (by simp) y
    have rd : fderiv ℝ (j∘F) y=(fderiv ℝ j (F y)).comp (fderiv ℝ F y) :=
      (HasFDerivAt.comp (f:=F) (g:=j) y jD.hasFDerivAt fD.hasFDerivAt).fderiv
    ext i k
    change immersionMetric G (j∘F) y (endUnitAxis i) (endUnitAxis k)=
      actualGraphNativeInducedMetricCLM G j (F y)
        (fderiv ℝ F y (endUnitAxis i)) (fderiv ℝ F y (endUnitAxis k))
    rw [actualGraph_native_induced_metricCLM_reads_true_immersion]
    unfold immersionMetric
    rw [rd]
    rfl
  have ht : actualGraphImmersionNativeH G (j∘F) 0=1 := same.self_of_nhds.trans h₀
  have htet (i k : Ix3) (v : SpaceModel) :
      fderiv ℝ (fun y=>actualGraphImmersionNativeH G (j∘F) y i k) 0 v=0 := by
    have E : (fun y=>actualGraphImmersionNativeH G (j∘F) y i k)=ᶠ[𝓝 (0:SpaceModel)]
        (fun y=>h y i k) := same.mono (fun _ H=>congrArg (fun W : Matrix Ix3 Ix3 ℝ=>W i k) H)
    rw [E.fderiv_eq,h'₀]
  have Dnear : ∀ᶠ y in 𝓝 (0:SpaceModel),DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ j (F y) :=
    soon.mono (fun y Y=>⟨FC.differentiable (by simp) y,
      (jC.contDiffAt (Oo.mem_nhds Y)).differentiableAt (by simp)⟩)
  have e : actualGraphImmersionNativeH G (j∘F) 0=
      actualNativeSpatialMetricPull (actualGraphImmersionNativeH G j) F 0 :=
    (actualGraph_true_induced_h_K_read_same_spatial_rechart G j n F 0 (a.symm ▸ JC)
      (FC.contDiffAt.of_le (by simp)) Dnear (a.symm ▸ Ot)).1
  have J₀ : (actualSpatialJacobian F 0).det≠0 := by
    have e' := congrArg Matrix.det (e.symm.trans ht)
    change (((actualSpatialJacobian F 0).transpose*actualGraphImmersionNativeH G j (F 0))*
      actualSpatialJacobian F 0).det=(1:Matrix Ix3 Ix3 ℝ).det at e'
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at e'
    intro Z
    simp [Z] at e'
  have C := actual_spatial_jacobian_det_continuousAt F 0 (FC.contDiffAt.of_le (by simp))
  have near : ∀ᶠ y in 𝓝 (0:SpaceModel),(actualSpatialJacobian F y).det≠0 :=
    C.eventually ((isOpen_ne (x:=(0:ℝ))).eventually_mem J₀)
  exact ⟨F,FC,a,ht,htet,soon.and near⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_native_normal_geometric_window_preserves_same_induced_chart
