import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_CENTRAL_JET_INVERSE_R2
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

theorem the_true_generator_labels_can_be_kept_while_the_last_coordinate_is_replaced_by_the_actual_defining_height_to_obtain_an_exact_native_horizon_chart_at_full_original_smoothness
    (R:SpaceTimeModel→OriginalGeneratorTubeParameters) (f:SpaceTimeModel→ℝ)
    (J:SpaceTimeModel≃L[ℝ]OriginalGeneratorTubeParameters)
    (r0:R 0=0) (f0:f 0=0) (rc:ContDiffAt ℝ ∞ R 0) (fc:ContDiffAt ℝ ∞ f 0)
    (rj:HasFDerivAt R J.toContinuousLinearMap 0) (radial:∀v,fderiv ℝ f 0 v=(J v).2.2):
    let W:=fun y:SpaceTimeModel=>((R y).1,((R y).2.1,f y))
    ∃ X:OriginalGeneratorTubeParameters→SpaceTimeModel, X 0=0 ∧ ContDiffAt ℝ ∞ X 0 ∧
      HasFDerivAt W J.toContinuousLinearMap 0 ∧ (∀ᶠ y in 𝓝 (0:SpaceTimeModel),X (W y)=y) ∧
      (∀ᶠ q in 𝓝 (0:OriginalGeneratorTubeParameters), W (X q)=q ∧ f (X q)=q.2.2) ∧
      ∀ᶠ y in 𝓝 (0:SpaceTimeModel),∀v,fderiv ℝ W y v=((fderiv ℝ R y v).1,((fderiv ℝ R y v).2.1,fderiv ℝ f y v)):=by
  let W:=fun y:SpaceTimeModel=>((R y).1,((R y).2.1,f y))
  let t:OriginalGeneratorTubeParameters→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ _ _
  let xy:OriginalGeneratorTubeParameters→L[ℝ](ℝ×ℝ):=(ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have wc:ContDiffAt ℝ ∞ W 0:=((t.contDiff.contDiffAt.comp 0 rc).prodMk ((xy.contDiff.contDiffAt.comp 0 rc).prodMk fc))
  have wz:W 0=0:=by change ((R 0).1,((R 0).2.1,f 0))=0;rw [r0,f0];rfl
  let D:=fun y:SpaceTimeModel=>(t.comp (fderiv ℝ R y)).prod ((xy.comp (fderiv ℝ R y)).prod (fderiv ℝ f y))
  have der(y:SpaceTimeModel)(rs:DifferentiableAt ℝ R y)(fs:DifferentiableAt ℝ f y):HasFDerivAt W (D y) y:=
    (t.hasFDerivAt.comp y rs.hasFDerivAt).prodMk ((xy.hasFDerivAt.comp y rs.hasFDerivAt).prodMk fs.hasFDerivAt)
  have jeq:D 0=J.toContinuousLinearMap:=by
    apply ContinuousLinearMap.ext
    intro y
    change ((fderiv ℝ R 0 y).1,((fderiv ℝ R 0 y).2.1,fderiv ℝ f 0 y))=J y
    rw [rj.fderiv,radial]
    rfl
  have d:HasFDerivAt W J.toContinuousLinearMap 0:=jeq ▸ der 0 (rc.differentiableAt (by decide)) (fc.differentiableAt (by decide))
  let E:=wc.toOpenPartialHomeomorph W d (by decide)
  have src:(0:SpaceTimeModel)∈E.source:=wc.mem_toOpenPartialHomeomorph_source d (by decide)
  have target:(0:OriginalGeneratorTubeParameters)∈E.target:=wz ▸ E.map_source src
  let X:=E.symm
  have x0:X (0:OriginalGeneratorTubeParameters)=0:=by rw [←wz];exact E.left_inv src
  have xc:ContDiffAt ℝ ∞ X 0:=wz ▸ wc.to_localInverse d (by decide)
  have sN:∀ᶠ y:SpaceTimeModel in 𝓝 0,y∈E.source:=E.open_source.mem_nhds src
  have tN:∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,q∈E.target:=E.open_target.mem_nhds target
  have rn:∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ (1+1) R y:=(show ContDiffAt ℝ (1+1) R 0 from rc.of_le (by simp)).eventually (by decide)
  have fn:∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ (1+1) f y:=(show ContDiffAt ℝ (1+1) f 0 from fc.of_le (by simp)).eventually (by decide)
  refine ⟨X,x0,xc,d,sN.mono (fun y h=>E.left_inv h),?_,?_⟩
  · filter_upwards [tN] with q hq
    have e:W (X q)=q:=E.right_inv hq
    exact ⟨e,congrArg (fun v:OriginalGeneratorTubeParameters=>v.2.2) e⟩
  · filter_upwards [rn,fn] with y ry fy
    intro v
    rw [(der y (ry.differentiableAt (by decide)) (fy.differentiableAt (by decide))).fderiv]
    rfl
end
end EMClassification
#print axioms EMClassification.the_true_generator_labels_can_be_kept_while_the_last_coordinate_is_replaced_by_the_actual_defining_height_to_obtain_an_exact_native_horizon_chart_at_full_original_smoothness
