import TOD2_REALIZATION_ACTUAL_OPEN_EUCLIDEAN_METRIC_TO_AMBIENT_WRITTEN_ISOMETRY_R6
import TOD2_REALIZATION_ACTUAL_SAME_CUT_FIRST_AND_SECOND_FORM_CHART_INVARIANCE_R3

/-! Read the actual published endH and endK from a native open
Euclidean reference chart, using its original ambient inclusion.
Nothing chooses the intrinsic end normal or changes the end labels. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1730000
local notation "E" => SpaceTimeModel

theorem original_cut_first_and_second_form_depend_only_on_actual_immersion_germ
    (G:Cov2) (f h:SpaceModel→E) (x:SpaceModel) (n:E) (H:f=ᶠ[𝓝 x] h) (i j:Ix3) :
    inducedCoord G f x i j=inducedCoord G h x i j∧
    secondCoord G f (fun _=>n) x i j=secondCoord G h (fun _=>n) x i j := by
  have q := H.eq_of_nhds
  have v : (fun y=>embeddingVelocity f y j)=ᶠ[𝓝 x](fun y=>embeddingVelocity h y j) :=
    H.fderiv.mono (fun y E₀=>congrArg (fun D:SpaceModel→L[ℝ]E=>D (endUnitAxis j)) E₀)
  have dx (a:Ix4) :
      fderiv ℝ (fun y=>axisRead a (embeddingVelocity f y j)) x=
      fderiv ℝ (fun y=>axisRead a (embeddingVelocity h y j)) x :=
    (v.fun_comp (axisRead a : E→ℝ)).fderiv_eq
  have dv (i:Ix3) : embeddingVelocity f x i=embeddingVelocity h x i:=
    congrArg (fun D:SpaceModel→L[ℝ]E=>D (endUnitAxis i)) H.fderiv_eq
  have dp (a:Ix4) : fderiv ℝ (fun y=>embeddingVelocity f y j a) x=
      fderiv ℝ (fun y=>embeddingVelocity h y j a) x:=dx a
  constructor
  · unfold inducedCoord
    rw [q,dv i,dv j]
  · unfold secondCoord embeddingAcceleration
    simp only [q,dv i,dv j,dp]

variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

theorem original_actual_end_h_and_K_read_from_same_natively_embedded_fields
    (U:Opens E) (f:U→M) (F:ContMDiff STModel STModel ∞ f)
    (G:MetricField M) (GS:SmoothTwoTensor G) (gLor:LorentzSignature G)
    (A:Cov2) (J:U→E≃L[ℝ]E)
    (DJ:∀z,(J z).toContinuousLinearMap=mfderiv STModel STModel f z)
    (H:∀z u v,G (f z) (J z u) (J z v)=chartB A z.val u v)
    (ι:SpaceModel→M) (n:(x:SpaceModel)→TVec (ι x))
    (b:SpaceModel→E) (x:SpaceModel) (y:U) (Y:b x=y.val)
    (B:ContDiffAt ℝ ∞ b x)
    (Bsame:∀ᶠ z in 𝓝 x,∃w:U,b z=w.val∧ι z=f w)
    (Aconn:MetricConnectionAt A y.val) (AJet:MetricJetAt A y.val)
    (AD:(A y.val).det≠0)
    (N:E) (N₀:(n x:E)=J y N) (i j:Ix3) :
    endH G ι x i j=inducedCoord A b x i j∧
    endK G ι n x i j=secondCoord A b (fun _=>N) x i j := by
  have I : ι x=f y:=by
    obtain ⟨w,W,Q⟩:=Bsame.self_of_nhds
    have R:w=y:=Subtype.ext (W.symm.trans Y)
    exact Q.trans (congrArg f R)
  let p:=f y
  let a:=extChartAt STModel y
  let e:=extChartAt STModel p
  let W:=e∘f∘a.symm
  obtain ⟨S,Val,P,D,Sur⟩:=original_open_Euclidean_embedding_to_ambient_written_isometry U f F G A J DJ H y
  have m : p∈e.source:=mem_extChartAt_source p
  have pt : W y.val∈e.target:=by
    rw [show W y.val=e p from Val]
    exact e.map_source m
  have Eq : (e∘ι)=ᶠ[𝓝 x](W∘b) := by
    have ay : b x∈a.target:=by
      rw [Y,←actual_euclidean_open_subtype_forward_reads_the_original_value U y y]
      exact a.map_source (mem_extChartAt_source y)
    have Broom : ∀ᶠ z in 𝓝 x,b z∈a.target:=
      B.continuousAt.eventually ((isOpen_extChartAt_target y).mem_nhds ay)
    filter_upwards [Bsame,Broom] with z Z Zt
    obtain ⟨w,Ew,Iw⟩:=Z
    have Z₀ : a.symm (b z)=w:=Subtype.ext
      ((actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U y (b z) Zt 0).1.trans Ew)
    change e (ι z)=e (f (a.symm (b z)))
    rw [Iw,Z₀]
  obtain ⟨gJ,gD,gS⟩:=actualRegularWrittenMetric G GS gLor p (Subset.refl _) _ pt
  have C₀ : ConnectionMap A (coordTensor G p) W y.val := by
    apply writtenIsometry_connection_map P Aconn
      (actualMetricConnectionAt G GS gLor p _ pt) AJet AD gJ gD gS Sur
    intro u v Hr
    have N₂ : chartBackward p p (u-v)=0:=by
      apply actualLorentz_nondegenerate G gLor p
      intro w
      have L : chartB (coordTensor G p) (e p) (chartForward p p w) (u-v)=0:=by
        rw [←Val,map_sub,Hr,sub_self]
      rw [chartB_read_at_source G p p m,chartBackward_forward p p m] at L
      exact L
    have K:=congrArg (chartForward p p) N₂
    rw [chartForward_backward p p m,map_zero] at K
    exact sub_eq_zero.mp K
  have WR : ∀ᶠ z in 𝓝 (b x),DifferentiableAt ℝ W z:=by
    rw [Y]
    have h : ContDiffAt ℝ 1 W y.val:=S.of_le (by simp)
    exact (h.eventually (by simp)).mono (fun _ h=>h.differentiableAt (by simp))
  have BR : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ b z:=by
    have h : ContDiffAt ℝ 1 b x:=B.of_le (by simp)
    exact (h.eventually (by simp)).mono (fun _ h=>h.differentiableAt (by simp))
  have R := original_cut_same_chart_isometry_transports_both_fundamental_forms
    A (coordTensor G p) b W x N (B.of_le (by simp)) (Y.symm ▸ P) (Y.symm ▸ C₀) WR BR i j
  have nR : (mfderiv STModel STModel e (ι x) (n x):E)=fderiv ℝ W (b x) N := by
    rw [Y,D,←N₀]
    change chartForward p (ι x) (n x)=chartForward p p (n x)
    exact congrArg (fun z:M=>(chartForward p z (n x):E)) I
  have Q := original_cut_first_and_second_form_depend_only_on_actual_immersion_germ
    (coordTensor G p) (e∘ι) (W∘b) x (fderiv ℝ W (b x) N) Eq i j
  constructor
  · unfold endH
    rw [I]
    exact Q.1.trans R.1
  · unfold endK
    rw [I]
    have E₀ : (mfderiv STModel STModel e p (n x:E):E)=fderiv ℝ W (b x) N:=
      (congrArg (fun z:M=>(mfderiv STModel STModel e z (n x:E):E)) I).symm.trans nR
    change secondCoord (coordTensor G p) (e∘ι)
      (fun _=>(mfderiv STModel STModel e p (n x:E):E)) x i j=_
    rw [E₀]
    exact Q.2.trans R.2

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_cut_first_and_second_form_depend_only_on_actual_immersion_germ
#print axioms EMClassification.ConverseGlue.original_actual_end_h_and_K_read_from_same_natively_embedded_fields
