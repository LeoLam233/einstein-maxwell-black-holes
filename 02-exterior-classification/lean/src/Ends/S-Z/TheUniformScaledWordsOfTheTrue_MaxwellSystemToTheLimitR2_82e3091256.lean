import C30RSeatEndsTheTrueDegenerateGaussianMetricAndItsOwnFaradayFieldHaveUniformLinearNearHorizonLimitsForAllTwelveNormalizedPhysicalComponentsAndEveryScaledWordAtAllMaterialTimesR4
import TOD4_DEGENERATE_END_ACTUAL_NH_NATIVE_SECOND_JET_POLYNOMIAL_R2
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]




/-- Convergence of the very same physical component, including its
two native metric derivatives, without imposing a new PDE-limit field. -/
theorem the_actual_uniform_linear_word_bounds_of_an_original_dilated_field_give_its_own_scalar_Hessian_convergence_at_each_genuine_original_point
 (f:SpaceTimeModel→ℝ)(W Ω:Set SpaceTimeModel)(oo:IsOpen Ω)(x:SpaceTimeModel)(xw:x∈W)
 (fc:ContDiffOn ℝ ∞ f Ω)(p:ActualTrueNearHorizonWordPrice W f)
 (ε:ℕ→ℝ)(e:∀n,ε n∈Ioo (0:ℝ) 1)(ez:Tendsto ε atTop (𝓝 0))
 (arg:∀n,actualNHDilation (ε n) x∈Ω)(ref:actualNHReferenceRadialScaleCL 0 x∈Ω):
 ActualNHScalarSecondJetConvergence x (fun n=>f∘actualNHDilation (ε n))
   (f∘actualNHReferenceRadialScaleCL 0):=by
 let A:=fun n=>f∘actualNHDilation (ε n)
 let B:=f∘actualNHReferenceRadialScaleCL 0
 have dc(t:ℝ):ContDiff ℝ ∞ (actualNHDilation t):=by
   have h:(fun z=>gncActualFourQuadrantBoostCL t⁻¹ z)=actualNHDilation t:=
    funext (gnc_actual_four_quadrant_boost_is_same_linear_map t⁻¹)
   rw [←h];exact (gncActualFourQuadrantBoostCL t⁻¹).contDiff
 have ac(n:ℕ):ContDiffAt ℝ ∞ (A n) x:=(fc.contDiffAt (oo.mem_nhds (arg n))).comp x (dc _).contDiffAt
 have bc:ContDiffAt ℝ ∞ B x:=(fc.contDiffAt (oo.mem_nhds ref)).comp x (actualNHReferenceRadialScaleCL 0).contDiff.contDiffAt
 have word(I:List Ix4):Tendsto (fun n=>gncActualOrdinaryWord I (A n) x) atTop
    (𝓝 (gncActualOrdinaryWord I B x)):=by
   obtain ⟨v,vp,h⟩:=p I
   have limit:Tendsto (fun n=>v*ε n) atTop (𝓝 0):=by simpa only [mul_zero] using (tendsto_const_nhds (x:=v)).mul ez
   rw [Metric.tendsto_nhds]
   intro d dp
   filter_upwards [limit.eventually (Iio_mem_nhds dp)] with n hn
   rw [Real.dist_eq]
   exact (h _ (e n) x xw).trans_lt hn
 have ax {g:SpaceTimeModel→ℝ}(c:ContDiffAt ℝ ∞ g x)(i:Ix4):DifferentiableAt ℝ (fun y=>chartPartial g y i) x:=by
   have df:ContDiffAt ℝ 1 (fderiv ℝ g) x:=c.fderiv_right (by simp)
   exact (df.clm_apply contDiffAt_const).differentiableAt (by norm_num)
 refine ⟨fun n=>(ac n).of_le (by simp),bc.of_le (by simp),
   ⟨fun n=>(ac n).differentiableAt (by simp),bc.differentiableAt (by simp),word [],fun i=>word [i]⟩,?_⟩
 intro j
 exact ⟨fun n=>ax (ac n) j,ax bc j,word [j],fun i=>word [i,j]⟩

/-- A physical metric slot may be rewritten on the original open neighborhood.
No globally fabricated extension of its quotient or of its tensor is used. -/
theorem a_true_second_jet_is_unchanged_by_actual_germ_identities_for_the_same_metric_components
 (x:SpaceTimeModel)(f g:ℕ→SpaceTimeModel→ℝ)(F G:SpaceTimeModel→ℝ)
 (jet:ActualNHScalarSecondJetConvergence x f F)
 (h:∀n,f n=ᶠ[𝓝 x]g n)(h0:F=ᶠ[𝓝 x]G):ActualNHScalarSecondJetConvergence x g G:=by
 have derive {a b:SpaceTimeModel→ℝ}(ab:a=ᶠ[𝓝 x]b)(j:Ix4):
    (fun y=>chartPartial a y j)=ᶠ[𝓝 x](fun y=>chartPartial b y j):=by
   filter_upwards [eventually_eventually_nhds.mpr ab] with y hy
   have hh:a=ᶠ[𝓝 y]b:=hy
   unfold chartPartial;rw [hh.fderiv_eq]
 exact ⟨fun n=>(jet.smooth n).congr_of_eventuallyEq (h n).symm,
   jet.smoothLimit.congr_of_eventuallyEq h0.symm,jet.first.congrNativeGerm h h0,
   fun j=>(jet.axes j).congrNativeGerm (fun n=>derive (h n) j) (derive h0 j)⟩

theorem a_time_independent_native_radial_polynomial_or_constant_has_its_literal_second_jet_limit
 (x:SpaceTimeModel)(u:SpaceTimeModel→ℝ)(s:ContDiff ℝ ∞ u):
 ActualNHScalarSecondJetConvergence x (fun _=>u) u:=by
 have dx(j:Ix4):DifferentiableAt ℝ (fun y=>chartPartial u y j) x:=by
   have d:ContDiff ℝ 1 (fderiv ℝ u):=s.fderiv_right (by simp)
   exact ((d.clm_apply (contDiff_const (c:=eAxis j))).differentiable (by norm_num)) x
 have dd:=s.differentiable (by simp) x
 exact ⟨fun _=>s.contDiffAt.of_le (by simp),s.contDiffAt.of_le (by simp),
  ⟨fun _=>dd,dd,tendsto_const_nhds,fun _=>tendsto_const_nhds⟩,
  fun j=>⟨fun _=>dx j,dx j,tendsto_const_nhds,fun _=>tendsto_const_nhds⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_uniform_linear_word_bounds_of_an_original_dilated_field_give_its_own_scalar_Hessian_convergence_at_each_genuine_original_point
#print axioms EMClassification.C30RSeatEnds.a_true_second_jet_is_unchanged_by_actual_germ_identities_for_the_same_metric_components
#print axioms EMClassification.C30RSeatEnds.a_time_independent_native_radial_polynomial_or_constant_has_its_literal_second_jet_limit
