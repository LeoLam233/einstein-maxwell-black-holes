import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_OPEN_SUBTYPE_COLUMNS_R3
import TOD2_NORM_HARMONIC_ACTUAL_ORBIT_INVERSE_CINFTY_R2

/-! For an actual smooth map out of a genuine four-axis open
submanifold, an invertible actual differential produces the
genuine written change of coordinates, in any receiving chart
containing the same point. No assumed written inverse. -/
namespace EMClassification.ConverseGlue
open Set Function Filter TopologicalSpace
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
local notation "E" => SpaceTimeModel

theorem actual_open_model_map_in_true_receiving_chart_has_exact_written_derivative
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
    (U:Opens E) (f:U→M) (x:U) (p:M)
    (H:ContMDiff STModel STModel ∞ f) (Y:f x∈(extChartAt STModel p).source) :
    let a:=extChartAt STModel x
    let e:=extChartAt STModel p
    let W:=e∘f∘a.symm
    ContDiffAt ℝ ∞ W x.val∧
    W x.val=e (f x)∧
    fderiv ℝ W x.val=(chartForward p (f x)).comp (mfderiv STModel STModel f x) := by
  intro a e W
  have aS : x∈a.source:=mem_extChartAt_source x
  have A : a x=x.val:=actual_euclidean_open_subtype_forward_reads_the_original_value U x x
  have Z : x.val∈a.target := A ▸ a.map_source aS
  have a₀ : a.symm x.val=x := A ▸ a.left_inv aS
  have F : ContMDiffAt STModel STModel ∞ a.symm x.val :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds Z)
  have Ee : ContMDiffAt STModel STModel ∞ e (f x) :=
    (contMDiffOn_extChartAt (I:=STModel) (x:=p)).contMDiffAt
      (by rw [←extChartAt_source (I:=STModel) p];exact extChartAt_source_mem_nhds' Y)
  have E₀ : ContMDiffAt STModel STModel ∞ e ((f∘a.symm) x.val) := by
    simpa only [Function.comp_apply,a₀] using Ee
  have Co : ContMDiffAt STModel STModel ∞ W x.val := E₀.comp x.val (H.contMDiffAt.comp x.val F)
  refine ⟨contMDiffAt_iff_contDiffAt.mp Co,by simp [W,a₀],?_⟩
  have d (v:E) : (show E from mfderiv STModel STModel a.symm x.val v)=v :=
    (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U x x.val Z v).2
  have DE:MDifferentiableAt STModel STModel e ((f∘a.symm) x.val):=E₀.mdifferentiableAt (by simp)
  have DF:MDifferentiableAt STModel STModel f (a.symm x.val):=H.contMDiffAt.mdifferentiableAt (by simp)
  have DA:MDifferentiableAt STModel STModel a.symm x.val:=F.mdifferentiableAt (by simp)
  have D₁ : (show E→L[ℝ]E from mfderiv STModel STModel (f∘a.symm) x.val)=mfderiv STModel STModel f x := by
    ext v : 1
    have Z₁ : (show E→L[ℝ]E from mfderiv STModel STModel f (a.symm x.val))=mfderiv STModel STModel f x :=
      congrArg (fun y:U=>(show E→L[ℝ]E from mfderiv STModel STModel f y)) a₀
    exact (mfderiv_comp_apply x.val DF DA v).trans
      (congrArg₂ (fun (J:E→L[ℝ]E) (w:E)=>J w) Z₁ (d v))
  have D₂ : (show E→L[ℝ]E from mfderiv STModel STModel e ((f∘a.symm) x.val))=chartForward p (f x) :=
    congrArg (fun y:M=>(show E→L[ℝ]E from mfderiv STModel STModel e y)) (congrArg f a₀)
  have D₃ : (show E→L[ℝ]E from mfderiv STModel STModel W x.val)=fderiv ℝ W x.val := mfderiv_eq_fderiv
  exact D₃.symm.trans ((mfderiv_comp x.val DE (DF.comp x.val DA)).trans
    (congrArg₂ (fun (A B:E→L[ℝ]E)=>A.comp B) D₂ D₁))

theorem actual_open_model_map_with_true_tangent_inverse_has_smooth_written_inverse
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
    (U:Opens E) (f:U→M) (x:U) (p:M)
    (H:ContMDiff STModel STModel ∞ f) (Y:f x∈(extChartAt STModel p).source)
    (J:Bijective (mfderiv STModel STModel f x)) :
    let a:=extChartAt STModel x
    let e:=extChartAt STModel p
    let W:=e∘f∘a.symm
    ∃ P:OpenPartialHomeomorph E E,
      (∀y,P y=W y)∧x.val∈P.source∧e (f x)∈P.target∧
      P.symm (e (f x))=x.val∧ContDiffAt ℝ ∞ P.symm (e (f x)) := by
  intro a e W
  obtain ⟨S,Q,D⟩:=actual_open_model_map_in_true_receiving_chart_has_exact_written_derivative U f x p H Y
  have I : Bijective (chartForward p (f x)) := by
    refine ⟨?_,?_⟩
    · intro u v h
      exact (chartBackward_forward p (f x) Y u).symm.trans
        ((congrArg (chartBackward p (f x)) h).trans (chartBackward_forward p (f x) Y v))
    · intro v
      exact ⟨chartBackward p (f x) v,chartForward_backward p (f x) Y v⟩
  let B:=fderiv ℝ W x.val
  have B₀ : Bijective B := by
    change Bijective (fderiv ℝ W x.val)
    rw [D]
    exact I.comp J
  let L: E≃L[ℝ]E := (LinearEquiv.ofBijective B.toLinearMap B₀).toContinuousLinearEquiv
  have D₀ : HasFDerivAt W L.toContinuousLinearMap x.val :=
    (S.differentiableAt (by simp)).hasFDerivAt
  let P:=S.toOpenPartialHomeomorph W D₀ (by simp)
  have X : x.val∈P.source := S.mem_toOpenPartialHomeomorph_source D₀ (by simp)
  have Y₀ : e (f x)∈P.target := Q ▸ S.image_mem_toOpenPartialHomeomorph_target D₀ (by simp)
  refine ⟨P,fun _=>rfl,X,Y₀,?_,Q ▸ S.to_localInverse D₀ (by simp)⟩
  have Q' : P x.val=e (f x) := Q
  rw [←Q']
  exact P.left_inv X

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_open_model_map_in_true_receiving_chart_has_exact_written_derivative
#print axioms EMClassification.ConverseGlue.actual_open_model_map_with_true_tangent_inverse_has_smooth_written_inverse
