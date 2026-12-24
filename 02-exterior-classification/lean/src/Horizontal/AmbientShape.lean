import C30RSeatHorizontalRankDivergence
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_CHART_UNIT_NORMAL_DIVERGENCE_IS_THE_ORIGINAL_IMMERSION_MAXIMAL_GAUGE_R5
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rAllNativeVectorJets (n:SpaceTimeModel→SpaceTimeModel) (z:SpaceTimeModel)
    (jets:∀i,DifferentiableAt ℝ (fun x=>n x i) z):DifferentiableAt ℝ n z := by
  have eq:n=(fun x=>∑i,n x i • eAxis i):=funext (fun x=>(sum_smul_eAxis (n x)).symm)
  rw [eq]
  apply DifferentiableAt.fun_sum;intro i hi;exact (jets i).smul (differentiableAt_const _)

theorem c30rJetMetricPairSym (A:Cov2) (x:SpaceTimeModel) (sy:(A x).transpose=A x) (u v:SpaceTimeModel):
    chartB A x u v=chartB A x v u := by
  rw [chartB_eval,chartB_eval,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj
  have s:A x j i=A x i j:=congrArg (fun Z:R4=>Z i j) sy
  rw [s];ring

/-- Differentiating the unit relation at first-jet regularity genuinely
kills the normal slot of the original Levi-Civita derivative. -/
theorem c30rOriginalUnitNormalKillsActualNormalDerivative (A:Cov2) (n:SpaceTimeModel→SpaceTimeModel) (x U:SpaceTimeModel)
    (jet:MetricJetAt A x) (det:(A x).det≠0) (sy:∀z,(A z).transpose=A z)
    (nd:DifferentiableAt ℝ n x) (un:∀ᶠ y in 𝓝 x,chartB A y (n y) (n y)= -1):
    chartB A x (n x) (chartCovariantVectorSlot A n x U)=0 := by
  let γ:=fun t:ℝ=>x+t • U
  have dγ:HasDerivAt γ U 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const U).const_add x
  have z:γ 0=x:=by simp [γ]
  have ndγ:HasDerivAt (n∘γ) (fderiv ℝ n x U) 0:=nd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dγ z.symm
  have jets:MetricJetAt A (γ 0):=z.symm ▸ jet
  have diff:=chartB_along A γ (n∘γ) (n∘γ) jets dγ ndγ ndγ
  have mo:Tendsto γ (𝓝 0) (𝓝 x):=by simpa only [z] using dγ.continuousAt.tendsto
  have eq:(fun t:ℝ=>chartB A (γ t) ((n∘γ) t) ((n∘γ) t))=ᶠ[𝓝 0]fun _=>(-1:ℝ):=mo.eventually un
  have free:=diff.unique ((hasDerivAt_const (0:ℝ) (-1:ℝ)).congr_of_eventuallyEq eq)
  simp only [Function.comp_apply,z] at free
  have sym (u v:SpaceTimeModel):chartB A x u v=chartB A x v u:=c30rJetMetricPairSym A x (sy x) u v
  have slot (y:SpaceTimeModel) (i j:Ix4):A y i j=A y j i:=congrArg (fun a:R4=>a j i) (sy y)
  rw [chartGamma_compatible det slot sym,sym _ (n x),sym (fderiv ℝ n x U) (n x)] at free
  rw [chartCovariantVectorSlot_apply,map_add]
  linarith only [free]

def c30rLeviCivitaShape (A:Cov2) (n:SpaceTimeModel→SpaceTimeModel) (x:SpaceTimeModel) (E:Ix3→SpaceTimeModel):Matrix Ix3 Ix3 ℝ:=
  let B:=Matrix.of (fun i j=>chartB A x (E i) (chartCovariantVectorSlot A n x (E j)))
  (2:ℝ)⁻¹ • (B+B.transpose)

set_option maxHeartbeats 0 in
/-- The trace of the symmetrized covariant derivative of the very same
true horizontal normal, in an arbitrary nonorthogonal horizontal frame.
The three horizontal directions need not commute or be integrable. -/
theorem c30rNativeAmbientDivergenceIsHorizontalShapeTrace
    (A:Cov2) (n:SpaceTimeModel→SpaceTimeModel) (x:SpaceTimeModel) (E:Ix3→SpaceTimeModel) (h:Matrix Ix3 Ix3 ℝ)
    (jet:MetricJetAt A x) (det:(A x).det≠0) (sy:∀z,(A z).transpose=A z)
    (nd:DifferentiableAt ℝ n x) (un:∀ᶠ y in 𝓝 x,chartB A y (n y) (n y)= -1)
    (perp:∀i,chartB A x (n x) (E i)=0) (pair:∀i j,chartB A x (E i) (E j)=h i j) (inv:IsUnit h.det):
    chartVectorDivergence A n x=Matrix.trace (h⁻¹*c30rLeviCivitaShape A n x E) := by
  let F:Ix4→SpaceTimeModel:=Fin.cases (n x) E
  let C:Matrix Ix4 Ix4 ℝ:=Matrix.of (fun i j=>F j i)
  let B:=chartCovariantVectorSlot A n x
  let T:Matrix Ix3 Ix3 ℝ:=Matrix.of (fun i j=>chartB A x (E i) (B (E j)))
  have sym (u v:SpaceTimeModel):chartB A x u v=chartB A x v u:=c30rJetMetricPairSym A x (sy x) u v
  have hs:h.transpose=h:=by ext i j;change h j i=h i j;rw [←pair,←pair,sym]
  have hi:h⁻¹.transpose=h⁻¹:=by rw [Matrix.transpose_nonsing_inv,hs]
  have gram:C.transpose*A x*C=actualGraphOneAxisBlock (-1) h:=by
    ext i j;rw [actualGraph_native_frame_matrices_read_the_true_bilinear_slots A x F F i j]
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact un.self_of_nhds
    · exact perp j
    · change chartB A x (E i) (n x)=0;rw [sym,perp]
    · exact pair i j
  have col (i j:Ix4):(C.transpose*A x*fluxTransferMatrix B*C) i j=chartB A x (F i) (B (F j)):=by
    rw [Matrix.mul_assoc (C.transpose*A x),actualGraph_native_connection_matrix_reads_each_true_frame_column B F]
    exact actualGraph_native_frame_matrices_read_the_true_bilinear_slots A x F (B∘F) i j
  have norm0:(C.transpose*A x*fluxTransferMatrix B*C) 0 0=0:=(col 0 0).trans (c30rOriginalUnitNormalKillsActualNormalDerivative A n x (n x) jet det sy nd un)
  have tr:=actualGraph_the_true_ambient_trace_equals_the_induced_shape_contraction_in_its_unit_normal_and_physical_tangent_frame (A x) C (fluxTransferMatrix B) h T inv gram norm0 (fun i j=>col i.succ j.succ)
  have tt:Matrix.trace (h⁻¹*T.transpose)=Matrix.trace (h⁻¹*T):=by
    calc
      _=Matrix.trace (h⁻¹*T.transpose).transpose:=(Matrix.trace_transpose _).symm
      _=Matrix.trace (T*h⁻¹):=by rw [Matrix.transpose_mul,Matrix.transpose_transpose,hi]
      _=_:=Matrix.trace_mul_comm _ _
  rw [chartVectorDivergence_isTrace A n x nd,tr]
  change Matrix.trace (h⁻¹*T)=Matrix.trace (h⁻¹*((2:ℝ)⁻¹ • (T+T.transpose)))
  rw [Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_add,Matrix.trace_add,tt];simp only [smul_eq_mul];ring

#print axioms c30rNativeAmbientDivergenceIsHorizontalShapeTrace
end
end EMClassification.Tod4
