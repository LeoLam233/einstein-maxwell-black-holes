import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_OWNS_SMOOTH_FIXED_SIGN_MAXWELL_AND_KOMAR_COVECTORS_AND_IDENTIFIES_THE_TRUE_ERNST_PRIMITIVE_DERIVATIVES_ON_ITS_OWN_SIDE_M100
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

/-- In its positive region a possibly virtual completion has an actual event
and an honest material derivative at every argument. Exterior differentiation
therefore commutes with this writing of the *same* stationary covector. The
destination of the virtual zero point never occurs in the proof. -/
theorem the_genuine_original_Komar_form_on_a_signed_or_completed_end_is_the_actual_exterior_derivative_of_its_own_written_stationary_covector_on_every_true_positive_point
    (H:ClassificationInput (M:=M) (S:=S))(J:E→M)(U:Set E)(uo:IsOpen U)
    (js:ContMDiffOn STModel STModel ∞ J U)
    (G:Cov2)(T:E→E)(gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G z i j) U)(ts:ContDiffOn ℝ ∞ T U)
    (metric:EqOn G (restMassActualNativeSpacetimeTensorPull J H.g) U)
    (gen:∀z∈U,mfderiv STModel STModel J z (T z)=H.T (J z)):
    EqOn (writtenKillingTwo G T) (restMassActualNativeSpacetimeTensorPull J (actualExteriorOne (fun p=>H.g p (H.T p)))) U:=by
  intro x hx
  let p:=J x
  let χ:=extChartAt STModel p
  let f:=χ∘J
  let A:ActualCovector M:=fun y=>H.g y (H.T y)
  let h:=actualCovectorChart A p
  let a:E→E→L[ℝ]ℝ:=fun z=>chartB G z (T z)
  have cχ:ContMDiffOn STModel STModel ∞ χ χ.source:=by
    simpa only [χ,extChartAt_source] using (contMDiffOn_extChartAt : ContMDiffOn STModel STModel ∞ (extChartAt STModel p) (chartAt E p).source)
  have hp:p∈χ.source:=mem_extChartAt_source p
  let W:=U∩J ⁻¹' χ.source
  have wo:IsOpen W:=js.continuousOn.isOpen_inter_preimage uo (isOpen_extChartAt_source p)
  have xw:x∈W:=⟨hx,hp⟩
  have jsAt(z)(hz:z∈W):ContMDiffAt STModel STModel ∞ J z:=js.contMDiffAt (uo.mem_nhds hz.1)
  have fs(z)(hz:z∈W):ContDiffAt ℝ ∞ f z:=contMDiffAt_iff_contDiffAt.mp
    ((cχ.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hz.2)).comp z (jsAt z hz))
  have inverse(z)(hz:z∈W):mfderiv STModel STModel J z=
      (mfderiv STModel STModel χ.symm (f z)).comp (fderiv ℝ f z):=by
    have bk:MDifferentiableAt STModel STModel χ.symm (f z):=
      ((contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (χ.map_source hz.2))).mdifferentiableAt (by simp)
    have fr:HasFDerivAt f (fderiv ℝ f z) z:=((fs z hz).differentiableAt (by simp)).hasFDerivAt
    have eq:J=ᶠ[𝓝 z] (χ.symm∘f):=by
      filter_upwards [wo.mem_nhds hz] with y hy
      exact (χ.left_inv hy.2).symm
    exact (bk.hasMFDerivAt.comp z fr.hasMFDerivAt).congr_of_eventuallyEq eq |>.mfderiv
  have equal:a=ᶠ[𝓝 x] pullChartOne f h:=by
    filter_upwards [wo.mem_nhds xw] with z hz
    apply ContinuousLinearMap.ext
    intro w
    have mm:=congrArg (fun g=>chartB (fun _=>g) z (T z) w) (metric hz.1)
    change chartB G z (T z) w=chartB (restMassActualNativeSpacetimeTensorPull J H.g) z (T z) w at mm
    have physical : chartB G z (T z) w=H.g (J z) (mfderiv STModel STModel J z (T z)) (mfderiv STModel STModel J z w):=
      mm.trans (actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g J z (T z) w)
    have actual : chartB G z (T z) w=H.g (J z) (H.T (J z)) (mfderiv STModel STModel J z w):=
      physical.trans (congrArg (fun v:TVec (J z)=>H.g (J z) v (mfderiv STModel STModel J z w)) (gen z hz.1))
    change chartB G z (T z) w=H.g (χ.symm (f z)) (H.T (χ.symm (f z))) (mfderiv STModel STModel χ.symm (f z) (fderiv ℝ f z w))
    have val:χ.symm (f z)=J z:=χ.left_inv hz.2
    rw [val]
    exact actual.trans (congrArg (fun L:E→L[ℝ]TVec (J z)=>H.g (J z) (H.T (J z)) (L w)) (inverse z hz))
  have da:DifferentiableAt ℝ a x:=
    ((((actual_chartMetricCLM_smooth G U gs) x hx).contDiffAt (uo.mem_nhds hx)).clm_apply ((ts x hx).contDiffAt (uo.mem_nhds hx))).differentiableAt (by simp)
  have dh:DifferentiableAt ℝ h (f x):=
    actualPhysicalOneCoord_differentiable H H.g H.g_smooth p (f x) (χ.map_source hp)
  have fo (w:E):fderiv ℝ f x w=mfderiv STModel STModel χ p (mfderiv STModel STModel J x w):=by
    have ch:MDifferentiableAt STModel STModel χ (J x):=(cχ.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hp)).mdifferentiableAt (by simp)
    have h:=mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel) (g:=χ) (f:=J) x ch ((jsAt x xw).mdifferentiableAt (by simp)) w
    rw [mfderiv_eq_fderiv] at h
    exact h
  ext i j
  calc
    writtenKillingTwo G T x i j = exteriorOneAt a x (eAxis i) (eAxis j):=(exteriorOneAt_axis a x da i j).symm
    _=exteriorOneAt h (f x) (fderiv ℝ f x (eAxis i)) (fderiv ℝ f x (eAxis j)):=by
      rw [exteriorOneAt_of_germ a (pullChartOne f h) x equal]
      exact exteriorOneAt_pull f h x _ _ ((fs x xw).of_le (by simp)) dh
    _=restMassActualNativeSpacetimeTensorPull J (actualExteriorOne A) x i j:=by
      rw [fo,fo]
      exact (actualExteriorOne_eval A p (mfderiv STModel STModel J x (eAxis i)) (mfderiv STModel STModel J x (eAxis j))).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_original_Komar_form_on_a_signed_or_completed_end_is_the_actual_exterior_derivative_of_its_own_written_stationary_covector_on_every_true_positive_point
