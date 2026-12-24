import C30RSeatEndsTheOriginalOrdinaryElectrovacHorizonPaysOneAndTheSameRegularNormalConnectionCovectorItsRadicalActionAndTheVanishingNullCurvatureOnItsWholeGraphRoomR2
import TOD2_CORNER_ACTUAL_AFFINE_CONNECTION_PRESERVES_SHIFTED_CUT_TRACE_R2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
universe uStrip
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0

/-- Pulling a true line connection back to a new angle/affine writer and
using its own null generator of scale scale adds d log|scale|. Its exterior
derivative is exactly the original two-form applied to the original
differential; both the original chart Hessian and the change of generator
Hessian cancel. The truth of this identity does not depend on the sign of
the physically attained affine generator. -/
def nativeOrdinaryPulledNormalForm
    {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    (η:F→F→L[ℝ]ℝ)(ψ:E→F)(w:E→ℝ)(x:E):E→L[ℝ]ℝ:=
  (η (ψ x)).comp (fderiv ℝ ψ x)+fderiv ℝ w x

private theorem native_normal_connection_pullback_curvature
    {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    (η:F→F→L[ℝ]ℝ)(ψ:E→F)(w:E→ℝ)(x a b:E)
    (he:DifferentiableAt ℝ η (ψ x))(hψ:ContDiffAt ℝ (1+1) ψ x)(hw:ContDiffAt ℝ (1+1) w x):
    let β:=nativeOrdinaryPulledNormalForm η ψ w
    DifferentiableAt ℝ (fun s=>β s b) x ∧
    fderiv ℝ (fun s=>β s b) x a-fderiv ℝ (fun s=>β s a) x b=
      (fderiv ℝ η (ψ x) (fderiv ℝ ψ x a)) (fderiv ℝ ψ x b)-
      (fderiv ℝ η (ψ x) (fderiv ℝ ψ x b)) (fderiv ℝ ψ x a):=by
  intro β
  let D:=fderiv ℝ ψ;let A:=fderiv ℝ w
  have dx:=hψ.differentiableAt (by norm_num)
  have dD:= (hψ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have dA:= (hw.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have formula(u v:E):DifferentiableAt ℝ (fun s=>β s v) x ∧
      fderiv ℝ (fun s=>β s v) x u=
        (fderiv ℝ η (ψ x) (D x u)) (D x v)+η (ψ x) (fderiv ℝ D x u v)+fderiv ℝ A x u v:=by
    have hv:=dD.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have hA:=dA.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have hJ:=(he.hasFDerivAt.comp x dx.hasFDerivAt).clm_apply hv
    have jet:=hJ.add hA
    refine ⟨jet.differentiableAt,?_⟩
    have read:=congrArg (fun Z:E→L[ℝ]ℝ=>Z u) jet.fderiv
    change fderiv ℝ (fun s=>(η (ψ s)) (D s v)+A s v) x u=_
    simpa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Pi.add_def,Pi.add_apply,add_comm,add_left_comm,add_assoc,D,A] using read
  refine ⟨(formula a b).1,?_⟩
  rw [(formula a b).2,(formula b a).2]
  have eqD:fderiv ℝ D x a b=fderiv ℝ D x b a:=hψ.isSymmSndFDerivAt (by norm_num) a b
  have eqA:fderiv ℝ A x a b=fderiv ℝ A x b a:=hw.isSymmSndFDerivAt (by norm_num) a b
  rw [eqD,eqA];abel

private theorem native_true_rewritten_covariant_derivative_of_the_affine_radical
    {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    (G:Cov2)(X Z:F→SpaceTimeModel)(η:F→F→L[ℝ]ℝ)(ψ:E→F)(scale:E→ℝ)(x u:E)
    (dx:DifferentiableAt ℝ X (ψ x))(dz:DifferentiableAt ℝ Z (ψ x))(dp:DifferentiableAt ℝ ψ x)
    (dl:DifferentiableAt ℝ scale x)(nl:scale x≠0)
    (reg:∀v,normCutPullNabla G X Z (ψ x) v=η (ψ x) v • Z (ψ x)):
    let V:=fun z:E=>scale z • Z (ψ z)
    normCutPullNabla G (X∘ψ) V x u=nativeOrdinaryPulledNormalForm η ψ (Real.log∘scale) x u • V x:=by
  intro V
  have base:normCutPullNabla G (X∘ψ) (Z∘ψ) x u=η (ψ x) (fderiv ℝ ψ x u) • Z (ψ x):=by
    rw [←reg]
    unfold normCutPullNabla
    rw [fderiv_comp x dz dp,fderiv_comp x dx dp];rfl
  have jet: fderiv ℝ (Real.log∘scale) x u=(scale x)⁻¹*fderiv ℝ scale x u:=by
    have d:=(Real.hasDerivAt_log nl).hasFDerivAt.comp x dl.hasFDerivAt
    have term:=congrArg (fun L:E→L[ℝ]ℝ=>L u) d.fderiv
    simpa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,mul_comm] using term
  change normCutPullNabla G (X∘ψ) (fun z=>scale z • (Z∘ψ) z) x u=_
  rw [WedgeEdge.original_normal_pull_covariant_smul G (X∘ψ) (Z∘ψ) scale x u dl (dz.comp x dp),base]
  change (fderiv ℝ scale x u) • Z (ψ x)+scale x • ((η (ψ x) (fderiv ℝ ψ x u)) • Z (ψ x))=
    (η (ψ x) (fderiv ℝ ψ x u)+fderiv ℝ (Real.log∘scale) x u) • (scale x • Z (ψ x))
  rw [jet,smul_smul,smul_smul,←add_smul]
  congr 1
  field_simp [nl] <;> ring

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The finite-strip comparison is derived from the actual null-area and
Einstein-Maxwell consequences of the graph. The writer need only provide
its regular coordinate reading ψ and the true, nonzero affine generator:
its nonzero scale, its generator-line registration and its parallel equation. In
particular the vanishing curvature, preservation of η, agreement of the
connection on the two cuts and their transverse slopes are NOT inputs. -/
theorem the_true_regular_ordinary_horizon_graph_pays_equal_normal_connection_traces_at_its_variable_height_cuts_on_every_actual_affinely_parametrized_strip_for_the_given_angular_parameter_space
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}{O:Set M}(D:H.ActualHorizonGraphBox p O)
    (price:ActualOrdinaryAffineNormalRoomPrice D):
    let q:=extChartAt STModel p p;let J:=fluxBoxFrame 1 (by norm_num)
    let X:=fun x:SpaceModel=>J (D.b x,x);let G:=nullFluxBoxMetric (coordTensor H.g p) q D.L
    let k:=chartGradient G (horizonActualGraphDefining D.b);let η:=horizonGeneratorPulledEta G X k (eAxis 0)
    ∃r>0,∀{Y:Type uStrip}[NormedAddCommGroup Y][NormedSpace ℝ Y],
      ∀(W:Set (ℝ×Y))(ψ:(ℝ×Y)→SpaceModel)(scale:(ℝ×Y)→ℝ),IsOpen W→
      (∀z∈W,ψ z∈ball (0:SpaceModel) r ∧ ContDiffAt ℝ (1+1) ψ z ∧ ContDiffAt ℝ (1+1) scale z ∧ scale z≠0 ∧
         (∃(l:SpaceModel)(c:ℝ),fderiv ℝ X (ψ z) l=k (X (ψ z)) ∧ fderiv ℝ ψ z (1,0)=c • l) ∧
         normCutPullNabla G (X∘ψ) (fun v=>scale v • k (X (ψ v))) z (1,0)=0)→
      let β:=nativeOrdinaryPulledNormalForm η ψ (Real.log∘scale)
      (∀z∈W,∀u:ℝ×Y,normCutPullNabla G (X∘ψ) (fun v=>scale v • k (X (ψ v))) z u=β z u • (scale z • k (X (ψ z)))) ∧
      (∀z∈W,β z (1,0)=0) ∧
      ∀(y:Y)(a b:ℝ),a≤b→(∀s∈Icc a b,(s,y)∈W)→∀(u:Y)(t₀ t₁:ℝ),β (a,y) (t₀,u)=β (b,y) (t₁,u):=by
  classical
  intro q J X G k η
  obtain ⟨r,rp,own⟩:=price
  refine ⟨r,rp,?_⟩
  intro Y _ _ W ψ scale wo spec β
  let w:=Real.log∘scale
  have wreg(z:ℝ×Y)(hz:z∈W):ContDiffAt ℝ (1+1) w z:=(Real.contDiffAt_log.mpr (spec z hz).2.2.2.1).comp z (spec z hz).2.2.1
  have material(z:ℝ×Y)(hz:z∈W)(u:ℝ×Y):
      normCutPullNabla G (X∘ψ) (fun v=>scale v • k (X (ψ v))) z u=β z u • (scale z • k (X (ψ z))):=by
    obtain ⟨disk,dψ,dscale,nscale,_⟩:=spec z hz
    obtain ⟨dX,dk,_,_,norm,_⟩:=own (ψ z) disk
    exact native_true_rewritten_covariant_derivative_of_the_affine_radical G X (k∘X) η ψ scale z u
      (dX.differentiableAt (by norm_num)) (show DifferentiableAt ℝ (k∘X) (ψ z) from (ContDiffAt.comp (g:=k) (f:=X) (ψ z) dk dX).differentiableAt (by norm_num)) (dψ.differentiableAt (by norm_num))
      (dscale.differentiableAt (by norm_num)) nscale norm
  have radial(z:ℝ×Y)(hz:z∈W):β z (1,0)=0:=by
    obtain ⟨disk,_,_,nscale,_,geod⟩:=spec z hz
    have Z:=material z hz (1,0)
    rw [geod] at Z
    exact (smul_eq_zero.mp Z.symm).resolve_right (smul_ne_zero nscale (own (ψ z) disk).2.2.1)
  have diff(z:ℝ×Y)(hz:z∈W)(v:ℝ×Y):DifferentiableAt ℝ (fun t=>β t v) z:=
    (native_normal_connection_pullback_curvature η ψ w z (1,0) v (own _ (spec z hz).1).2.2.2.1 (spec z hz).2.1 (wreg z hz)).1
  have horizontal(z:ℝ×Y)(hz:z∈W)(u:Y):
      fderiv ℝ (fun t=>β t (0,u)) z (1,0)=fderiv ℝ (fun t=>β t (1,0)) z (0,u):=by
    obtain ⟨disk,dψ,_,_,⟨l,c,rl,vel⟩,_⟩:=spec z hz
    obtain ⟨_,_,_,de,_,_,raw⟩:=own (ψ z) disk
    let y:=ψ z;let v:=fderiv ℝ ψ z (0,u)
    have act (θ:SpaceModel→SpaceModel→L[ℝ]ℝ) (t a b:SpaceModel) (dθ:DifferentiableAt ℝ θ t) :
        fderiv ℝ (fun s=>θ s b) t a = fderiv ℝ θ t a b := by
      have c:=congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L a) (dθ.hasFDerivAt.clm_apply (hasFDerivAt_const b t)).fderiv
      simpa [ContinuousLinearMap.flip_apply] using c
    have ev(a b:SpaceModel):fderiv ℝ (fun t=>η t b) y a=fderiv ℝ η y a b:=act η y a b de
    have zero:=raw l v rl
    rw [ev,ev] at zero
    have h:=(native_normal_connection_pullback_curvature η ψ w z (1,0) (0,u) de dψ (wreg z hz)).2
    apply sub_eq_zero.mp
    rw [h,vel,map_smul]
    change c*(fderiv ℝ η y l v)-(fderiv ℝ η y v) (c • l)=0
    rw [map_smul,zero];ring
  exact ⟨material,radial,fun y a b ab strip u t₀ t₁=>WedgeEdge.original_affine_horizon_connection_reads_same_transverse_trace β W wo radial diff horizontal y a b ab u strip t₀ t₁⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_regular_ordinary_horizon_graph_pays_equal_normal_connection_traces_at_its_variable_height_cuts_on_every_actual_affinely_parametrized_strip_for_the_given_angular_parameter_space
