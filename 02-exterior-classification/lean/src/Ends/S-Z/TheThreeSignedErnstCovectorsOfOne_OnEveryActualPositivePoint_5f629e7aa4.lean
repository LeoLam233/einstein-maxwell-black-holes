import C30RSeatEndsTheExteriorDerivativeOfTheActualStationaryCovectorInAnyTruePositivePartOfASignedOrVirtualEndChartIsExactlyTheOriginalKomarFormOnAllFourNativeColumnsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Only the *positive* material points are mapped smoothly into spacetime. On a
missing face the smooth tensors and the sign belong to the completed four-dimensional
coordinate room, not to a purported missing spacetime event. -/
theorem the_same_real_orientation_pulls_the_original_Hodge_star_to_a_fixed_smooth_signed_matrix_everywhere_on_the_actual_positive_part
    (H:ClassificationInput (M:=M) (S:=S)){Ω:Set M}(o:ActualOrientationOn Ω)
    (X:E→M)(x:E)(js:ContMDiffAt STModel STModel ∞ X x)(live:X x∈Ω)
    (B:MetricField M)(G F:Cov2)(met:G x=restMassActualNativeSpacetimeTensorPull X H.g x)
    (read:F x=restMassActualNativeSpacetimeTensorPull X B x)(det:(G x).det<0)
    (σ:ℝ)(unit:σ=1 ∨ σ= -1)
    (oriented:0<σ*o.sign (X x) ((extChartAt STModel (X x)) (X x))*
      (actualChartJacobian ((extChartAt STModel (X x))∘X) x).det):
    writtenFixedHodge G F σ x=restMassActualNativeSpacetimeTensorPull X (actualOrientedDual o H.g B) x:=by
  let p:=X x
  let χ:=extChartAt STModel p
  let f:=χ∘X
  let z:=f x
  let L:=actualChartJacobian f x
  have own:p∈χ.source:=mem_extChartAt_source p
  have ins:z∈χ.target:=χ.map_source own
  have old:χ.symm z∈Ω:=by change χ.symm (χ p)∈Ω;rw[χ.left_inv own];exact live
  have pull (K:MetricField M):restMassActualNativeSpacetimeTensorPull X K x=L.transpose*coordTensor K p z*L:=
    rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient X K x p js own
  have eq:physicalPointDual (G x) (F x) σ=L.transpose*physicalPointDual (coordTensor H.g p z) (coordTensor B p z) (o.sign p z)*L:=
    physicalPointDual_covariant _ _ _ _ _ _ _ unit (o.sign_unit p z ins old)
      (actualWritten_lorentz_det_negative H.g H.lorentz p ins) det (met.trans (pull _)) (read.trans (pull _)) oriented
  have dual:physicalPointDual (coordTensor H.g p z) (coordTensor B p z) (o.sign p z)=coordTensor (actualOrientedDual o H.g B) p z:=by
    ext i j
    exact (physicalPointDual_eq_coord (coordTensor H.g p) (coordTensor B p) z (o.sign p z) i j).trans
      (actualOrientedDual_chart_receipt o H.g B H.lorentz p z ins old i j).symm
  have signed:writtenFixedHodge G F σ x=physicalPointDual (G x) (F x) σ:=by
    ext i j;exact (physicalPointDual_eq_coord G F x σ i j).symm
  exact signed.trans (eq.trans ((congrArg (fun Z:FourMatrix=>L.transpose*Z*L) dual).trans (pull _).symm))

theorem the_same_signed_stationary_metric_and_two_form_pay_all_three_true_Ernst_differentials_on_the_positive_material_region_even_if_the_corner_is_not_in_spacetime
    (H:ClassificationInput (M:=M) (S:=S)){t₀:ℝ}(D:RestActualOriginalPhysicalEndReceipt H t₀)
    (X:E→M)(V U:Set E)(vo:IsOpen V)(uo:IsOpen U)(sub:U⊆V)(js:ContMDiffOn STModel STModel ∞ X U)(inside:MapsTo X U H.outside)
    (G F:Cov2)(T:E→E)(gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G z i j) V)
    (fs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>F z i j) V)(ts:ContDiffOn ℝ ∞ T V)(det:∀z∈V,(G z).det<0)
    (met:EqOn G (restMassActualNativeSpacetimeTensorPull X H.g) U)
    (em:EqOn F (restMassActualNativeSpacetimeTensorPull X H.F) U)
    (gen:∀x∈U,mfderiv STModel STModel X x (T x)=H.T (X x))
    (σ:ℝ)(unit:σ=1 ∨ σ= -1)
    (orientation:∀x∈U,0<σ*D.orientation.sign (X x) ((extChartAt STModel (X x)) (X x))*
      (actualChartJacobian ((extChartAt STModel (X x))∘X) x).det):
    let e:=fun z:E=>chartB F z (T z)
    let b:=fun z:E=>chartB (writtenFixedHodge G F σ) z (T z)
    let w:=fun z:E=>chartB (writtenFixedHodge G (writtenKillingTwo G T) σ) z (T z)
    ContDiffOn ℝ ∞ e V ∧ ContDiffOn ℝ ∞ b V ∧ ContDiffOn ℝ ∞ w V ∧
      ∀x∈U,HasFDerivAt (D.electric∘X) (e x) x ∧
        HasFDerivAt (D.magnetic∘X) (b x) x ∧
        HasFDerivAt (D.twist∘X) (w x-(2:ℝ) • ((D.electric (X x)) • b x-(D.magnetic (X x)) • e x)) x:=by
  intro e b w
  let K:=actualExteriorOne (fun p=>H.g p (H.T p))
  have ks(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>writtenKillingTwo G T z i j) V:=by
    intro z hz
    have one(k:Ix4):ContDiffAt ℝ ∞ (fun z=>writtenKillingOne G T z k) z:=
      (((((actual_chartMetricCLM_smooth G V gs) z hz).contDiffAt (vo.mem_nhds hz)).clm_apply
        (ts.contDiffAt (vo.mem_nhds hz))).clm_apply contDiffAt_const)
    have jet(k l:Ix4):ContDiffAt ℝ ∞ (fun y=>chartPartial (fun u=>writtenKillingOne G T u k) y l) z:=
      ((one k).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact ((jet j i).sub (jet i j)).contDiffWithinAt
  have row(B:Cov2)(reg:∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) V):
      ContDiffOn ℝ ∞ (fun z=>chartB B z (T z)) V:=(actual_chartMetricCLM_smooth B V reg).clm_apply ts
  have kr:EqOn (writtenKillingTwo G T) (restMassActualNativeSpacetimeTensorPull X K) U:=
    the_genuine_original_Komar_form_on_a_signed_or_completed_end_is_the_actual_exterior_derivative_of_its_own_written_stationary_covector_on_every_true_positive_point
      H X U uo js G T (fun i j=>(gs i j).mono sub) (ts.mono sub) met gen
  refine ⟨row _ fs,row _ (norm_actual_written_fixed_Hodge_coefficients_CTop_on V G F σ gs fs det),
    row _ (norm_actual_written_fixed_Hodge_coefficients_CTop_on V G _ σ gs ks det),?_⟩
  intro x hx
  have smooth:=js.contMDiffAt (uo.mem_nhds hx)
  have md:=smooth.mdifferentiableAt (by simp)
  let L:E→L[ℝ]TVec (X x):=mfderiv STModel STModel X x
  have dual(B:MetricField M)(Z:Cov2)(h:Z x=restMassActualNativeSpacetimeTensorPull X B x):=
    the_same_real_orientation_pulls_the_original_Hodge_star_to_a_fixed_smooth_signed_matrix_everywhere_on_the_actual_positive_part
      H D.orientation X x smooth (inside hx) B G Z (met hx) h (det x (sub hx)) σ unit (orientation x hx)
  have evaluate(B:MetricField M)(Z:Cov2)(read:Z x=restMassActualNativeSpacetimeTensorPull X B x)(v:E):
      chartB Z x (T x) v=B (X x) (H.T (X x)) (L v):=by
    have wr:=congrArg (fun a:FourMatrix=>chartB (fun _=>a) x (T x) v) read
    exact wr.trans ((actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings B X x (T x) v).trans
      (congrArg (fun t:TVec (X x)=>B (X x) t (L v)) (gen x hx)))
  have ea(v:E):e x v=H.F (X x) (H.T (X x)) (L v):=evaluate _ _ (em hx) v
  have eb(v:E):b x v=actualOrientedDual D.orientation H.g H.F (X x) (H.T (X x)) (L v):=evaluate _ _ (dual _ _ (em hx)) v
  have ew(v:E):w x v=actualOrientedDual D.orientation H.g K (X x) (H.T (X x)) (L v):=evaluate _ _ (dual _ _ (kr hx)) v
  have original(p:M→ℝ)(a:TVec (X x)→L[ℝ]ℝ)(der:HasMFDerivAt STModel RModel p (X x) a):
      HasFDerivAt (p∘X) (a.comp L) x:=(der.comp x md.hasMFDerivAt).hasFDerivAt
  have dE : (H.F (X x) (H.T (X x))).comp L=e x:=ContinuousLinearMap.ext (fun v=> (ea v).symm)
  have dB : (actualOrientedDual D.orientation H.g H.F (X x) (H.T (X x))).comp L=b x:=ContinuousLinearMap.ext (fun v=> (eb v).symm)
  have dW : (actualCorrectedTwistTwo H D.orientation D.electric D.magnetic (X x) (H.T (X x))).comp L=
      w x-(2:ℝ) • ((D.electric (X x)) • b x-(D.magnetic (X x)) • e x):=by
    apply ContinuousLinearMap.ext
    intro v
    change actualOrientedDual D.orientation H.g K (X x) (H.T (X x)) (L v) - 2*(D.electric (X x)*actualOrientedDual D.orientation H.g H.F (X x) (H.T (X x)) (L v)-D.magnetic (X x)*H.F (X x) (H.T (X x)) (L v))=
      w x v - 2*(D.electric (X x)*b x v-D.magnetic (X x)*e x v)
    rw [ea v,eb v,ew v]
  exact ⟨dE ▸ original _ _ (D.dElectric _ (inside hx)),dB ▸ original _ _ (D.dMagnetic _ (inside hx)),
    dW ▸ original _ _ (D.dTwist _ (inside hx))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_real_orientation_pulls_the_original_Hodge_star_to_a_fixed_smooth_signed_matrix_everywhere_on_the_actual_positive_part
#print axioms EMClassification.C30RSeatEnds.the_same_signed_stationary_metric_and_two_form_pay_all_three_true_Ernst_differentials_on_the_positive_material_region_even_if_the_corner_is_not_in_spacetime
