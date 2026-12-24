
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_TIME_SHIFT_AND_OBSERVER_FIRST_AXIS_R5
import TOD2_REALIZATION_ACTUAL_GLOBAL_SMOOTH_HOMEOMORPH_TRANSPORT_EQUIV_R2
import TOD2_REALIZATION_KN_ACTUAL_EXACT_ELECTROVAC_AND_DIRECTED_DOC_ASSEMBLY_R3

/-! The actual Cartesian coordinates compose with the original
ambient embedding. They have the same stationary generator, tensor
and future cone, not independently chosen ADM data. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_lifted_Cartesian_open_chart_has_same_metric_clock_and_generator
    (P:Parameters) (G:MetricField M) (V T:(x:M)→TVec x) (φ:StationaryFlow M)
    (VT:∀x,G x (V x) (V x)<0) (GG:Generates φ T) :
    let X:=KNExteriorCarrier P
    let U:=knActualShiftedFourCartesianOpen P
    let a:=(knActualCartesianWrite P).symm
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(f:X→M) (_F:ContMDiff STModel STModel ∞ f) (_C:IsOpenEmbedding f)
      (J:X→E≃L[ℝ]E),
      (∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)→
      (∀x u v,G (f x) (J x u) (J x v)=knActualNativeBLMetric P x u v)→
      (∀x u,FutureCausal G V (f x) (J x u)↔
        FutureCausal (knActualNativeBLMetric P) (knActualNativeBLObserver P) x u)→
      (∀t x,φ.eval t (f x)=f (knOriginalExteriorTimeShift P t x))→
      let K:=f∘a
      ∃D:U→E≃L[ℝ]E,
        ContMDiff STModel STModel ∞ K ∧ IsOpenEmbedding K∧range K=range f∧
        (∀z,(D z).toContinuousLinearMap=mfderiv STModel STModel K z)∧
        (∀z:U,knActualShiftedCompactDelta P (‖spatialOf z.val‖⁻¹)≠0→∀u v:E,
          G (K z) (D z u) (D z v)=chartB (knActualCompactWrittenMetric P) z.val u v)∧
        (∀z:U,0<axisRead 0 ((D z).symm (V (K z))))∧
        (∀z:U,∀u:E,FutureCausal G V (K z) (D z u)↔G (K z) (D z u) (D z u)≤0∧0<axisRead 0 u)∧
        ∀z:U,T (K z)=D z (eAxis 0) := by
  intro X U a
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  change ∀(f:X→M) (_F:ContMDiff STModel STModel ∞ f) (_C:IsOpenEmbedding f) (J:X→E≃L[ℝ]E),_
  intro f F C J DJ Gx Ox H K
  obtain ⟨af,as⟩:=kn_actual_entire_Cartesian_write_and_inverse_are_smooth P
  let A (z:U):E≃L[ℝ]E:=originalActualSmoothHomeomorphDerivativeEquiv a as af z
  have Ax (z:U):(A z).toContinuousLinearMap=mfderiv STModel STModel a z:=rfl
  let D (z:U):E≃L[ℝ]E:=(A z).trans (J (a z))
  have Ks:ContMDiff STModel STModel ∞ K:=F.comp as
  have Kr:range K=range f:=by rw [show K=f∘a from rfl,range_comp,a.surjective.range_eq,image_univ]
  have D₀ (z:U):(D z).toContinuousLinearMap=mfderiv STModel STModel K z:=by
    apply ContinuousLinearMap.ext
    intro u
    have Y:=mfderiv_comp_apply z (F.contMDiffAt.mdifferentiableAt (by simp))
      (as.contMDiffAt.mdifferentiableAt (by simp)) u
    change (mfderiv STModel STModel K z u:E)=_
      at Y
    have S:=congrArg (fun m:E→L[ℝ]E=>m u) (Ax z)
    have B:=congrArg (fun m:E→L[ℝ]E=>m ((A z) u)) (DJ (a z))
    change J (a z) ((A z) u)=(mfderiv STModel STModel K z u:E)
    exact B.trans ((congrArg (fun v:E=>(mfderiv STModel STModel f (a z) v:E)) S).trans Y.symm)
  refine ⟨D,Ks,C.comp a.isOpenEmbedding,Kr,D₀,?_,?_,?_,?_⟩
  · intro z Z u v
    have H₀:=kn_actual_compact_cartesian_written_metric_reads_native_pull P z Z u v
    change G (f (a z)) (J (a z) ((A z) u)) (J (a z) ((A z) v))=_
    rw [Gx]
    exact H₀
  · intro z
    let u:=(D z).symm (V (K z))
    have U₀ : D z u=V (K z):=(D z).apply_symm_apply _
    have FX : FutureCausal G V (f (a z)) (J (a z) ((A z) u)):=by
      change FutureCausal G V (K z) (D z u)
      rw [U₀]
      exact ⟨(VT (K z)).le,VT (K z)⟩
    exact ((kn_actual_future_BL_vector_read_in_Cartesian_has_exact_positive_time_sign P z u).mp
      ((Ox (a z) ((A z) u)).mp FX)).2
  · intro z u
    change FutureCausal G V (f (a z)) (J (a z) ((A z) u))↔
      G (f (a z)) (J (a z) ((A z) u)) (J (a z) ((A z) u))≤0∧0<axisRead 0 u
    rw [Ox,Gx]
    exact kn_actual_future_BL_vector_read_in_Cartesian_has_exact_positive_time_sign P z u
  · intro z
    let s:=knActualCartesianTimeShift P
    have W (t:ℝ) (y:U):φ.eval t (K y)=K (s t y):=by
      change φ.eval t (f (a y))=f (a (s t y))
      rw [H,kn_actual_native_Cartesian_time_shift_intertwines_BL]
    have S (y:U):=kn_actual_native_Cartesian_time_shift_velocity_is_exact_first_column P y
    have Q:=original_actual_flow_intertwining_pushes_same_time_generator K
      (fun y=>Ks.contMDiffAt.mdifferentiableAt (by simp)) s φ.eval
      (fun y=>(S y).1.contMDiffAt.mdifferentiableAt (by simp)) (fun y=>(S y).2.1)
      W D D₀ z
    have C₀: (velocity (fun t=>φ.eval t (K z)) 0:E)=T (K z):=by
      have H₀:=(GG (K z)).2 0
      change (velocity (fun t=>φ.eval t (K z)) 0:E)=T (φ.eval 0 (K z)) at H₀
      exact H₀.trans (congrArg (fun y:M=>(T y:E)) (φ.zero (K z)))
    rw [C₀,(S z).2.2] at Q
    exact Q

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_lifted_Cartesian_open_chart_has_same_metric_clock_and_generator
