import TOD2_CORNER_ACTUAL_NORMAL_AFFINE_MULTIPLIER_DERIVATIVE
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem the_true_second_jet_of_a_smooth_connection_map_fixing_the_original_surface_germ_intertwines_its_actual_pulled_normal_covariant_derivative
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y](g:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(j L:Y→SpaceTimeModel)(a:Y→ℝ)
    (y u:Y)(js:DifferentiableAt ℝ j y)(ls:DifferentiableAt ℝ L y)(fs:ContDiffAt ℝ (1+1) F (j y))
    (fix:(F∘j)=ᶠ[𝓝 y]j)(conn:ConnectionMap g g F (j y))
    (mult:∀ᶠ z in 𝓝 y,fderiv ℝ F (j z) (L z)=a z • L z):
    normCutPullNabla g j (fun z=>a z • L z) y u=fderiv ℝ F (j y) (normCutPullNabla g j L y u):=by
  let J:=fderiv ℝ F (j y);let v:=fderiv ℝ j y u
  have ds:DifferentiableAt ℝ (fderiv ℝ F) (j y):=fs.fderiv_right_succ.differentiableAt (by simp)
  have df:DifferentiableAt ℝ F (j y):=fs.differentiableAt (by norm_num)
  have f0:F (j y)=j y:=fix.self_of_nhds
  have tangent:J v=v:=by
    have h:fderiv ℝ (F∘j) y=fderiv ℝ j y:=fix.fderiv_eq
    rw [fderiv_comp y df js] at h
    exact congrArg (fun x:Y→L[ℝ]SpaceTimeModel=>x u) h
  let A:=fun z:Y=>fderiv ℝ F (j z)
  let N:=fun z:Y=>A z (L z)
  have normal:N=ᶠ[𝓝 y]fun z=>a z • L z:=mult
  have dN:fderiv ℝ N y u=J (fderiv ℝ L y u)+fderiv ℝ (fderiv ℝ F) (j y) v (L y):=by
    change fderiv ℝ (fun z=>A z (L z)) y u=_
    have Ader:DifferentiableAt ℝ A y:=ds.comp y js
    rw [fderiv_clm_apply Ader ls]
    have da:fderiv ℝ A y=(fderiv ℝ (fderiv ℝ F) (j y)).comp (fderiv ℝ j y):=fderiv_comp y ds js
    rw [da];rfl
  have c:=conn v (L y)
  change fderiv ℝ (fderiv ℝ F) (j y) v (L y)+chartGamma g (F (j y)) (J v) (J (L y))=J (chartGamma g (j y) v (L y)) at c
  rw [f0,tangent] at c
  change fderiv ℝ (fun z=>a z • L z) y u+chartGamma g (j y) v (a y • L y)=J (fderiv ℝ L y u+chartGamma g (j y) v (L y))
  rw [←normal.fderiv_eq,dN,←mult.self_of_nhds,J.map_add,add_assoc,c]
end
end EMClassification
#print axioms EMClassification.the_true_second_jet_of_a_smooth_connection_map_fixing_the_original_surface_germ_intertwines_its_actual_pulled_normal_covariant_derivative
