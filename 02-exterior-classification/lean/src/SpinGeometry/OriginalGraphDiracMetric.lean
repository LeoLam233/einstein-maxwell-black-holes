import C30RSeatSpin.OriginalADMWeakRows

/-! A true first jet and an exponentially small weighted Dirac metric cost
on the original positive-mass ADM end. The assumptions for the horizontal
graph contain its own measured slope and derivative only; differentiability
of its induced metric is itself obtained by differentiating the original
rank-one germ, not postulated independently. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux PairedGeometry RestNewton
open scoped Topology ContDiff Manifold Matrix
noncomputable section

def TrueHorizontalGraphWeakJetAt (γ h:SpatialCov2) (L:SpaceModel→ℝ) (V:SpaceModel→Ix3→ℝ) (A:ℝ) (x:SpaceModel) : Prop :=
  (∀i j:Ix3,(fun y=>L y^2*h y i j)=ᶠ[𝓝 x](fun y=>γ y i j-L y^2*V y i*V y j)) ∧
  (∀i:Ix3,DifferentiableAt ℝ (fun y=>V y i) x) ∧
  (∀i:Ix3,|V x i|≤A*‖x‖^(-(2:ℝ)+1/24)) ∧
  (∀i k:Ix3,|graphDir (endUnitAxis k) (fun y=>V y i) x|≤A*‖x‖^(-(5/2:ℝ)+1/24))

theorem actual_horizontal_graph_metric_differentiable_from_its_own_rank_one_germ
    {γ h:SpatialCov2} {L:SpaceModel→ℝ} {V:SpaceModel→Ix3→ℝ} {A:ℝ} {x:SpaceModel}
    (graph:TrueHorizontalGraphWeakJetAt γ h L V A x) (px:0<L x) (dL:DifferentiableAt ℝ L x)
    (i j:Ix3) (dg:DifferentiableAt ℝ (fun z=>γ z i j) x) :
    DifferentiableAt ℝ (fun z=>h z i j) x := by
  let f:=fun y:SpaceModel=> (γ y i j-L y^2*V y i*V y j)/(L y)^2
  have dSq:DifferentiableAt ℝ (fun z:SpaceModel=>(L z)^2) x:=dL.pow 2
  have dN:DifferentiableAt ℝ (fun z:SpaceModel=>γ z i j-L z^2*V z i*V z j) x:=
    dg.sub ((dSq.mul (graph.2.1 i)).mul (graph.2.1 j))
  have df:DifferentiableAt ℝ f x:=by
    simpa only [f,div_eq_mul_inv,Pi.inv_apply] using dN.fun_mul (dSq.inv (pow_ne_zero _ px.ne'))
  apply df.congr_of_eventuallyEq
  filter_upwards [graph.1 i j,dL.continuousAt.eventually_ne px.ne'] with y eq nz
  apply (eq_div_iff (pow_ne_zero 2 nz)).mpr
  rw [mul_comm]
  exact eq

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_measured_H_with_its_actual_weak_horizontal_graph_produces_the_whole_integrable_Dirac_metric_jet
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass) {X:Type*} {f:Filter X} (pt:X→SpaceModel)
    (far:Tendsto (fun z=>‖pt z‖) f atTop) (h:SpatialCov2) (V:SpaceModel→Ix3→ℝ) (A:ℝ) (an:0≤A)
    (s:X→ℝ) (clock:∀ᶠz in f,s z=Real.log ‖pt z‖)
    (graph:∀ᶠz in f,TrueHorizontalGraphWeakJetAt (fun y=>restActualPhysicalOrbitMetric O.A.toPhysicalChart.metric
      (restTimeWrittenSlice τ y)) h (trueOuterErnstLapse H τ O) V A (pt z)) :
    let L:=trueOuterErnstLapse H τ O
    let g:=nativeSpinConformalMetric h L
    Tendsto (fun z i j=>g (pt z) i j) f (𝓝 actualSpinIdentitySlots) ∧
      ∃K≥0,∀ᶠz in f,L (pt z)^2*actualNativeMetricAxisJetCost g (pt z)≤K*Real.exp (-(1/3:ℝ)*s z) := by
  intro L g
  let γ:=fun y=>restActualPhysicalOrbitMetric O.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
  obtain ⟨C,cn,phys⟩:=original_ADM_pays_every_non_graph_weak_power_row_on_each_escaping_filter H τ O mp pt far
  let K:=max A C
  have kn:0≤K:=an.trans (le_max_left _ _)
  have enlarge (x:SpaceModel) (n:ℝ) : C*‖x‖^n≤K*‖x‖^n:=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have widen (x:SpaceModel) (n:ℝ) : A*‖x‖^n≤K*‖x‖^n:=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have stock:=actual_spin_the_weaker_original_cartesian_graph_estimate_implies_both_nearly_flat_metric_and_true_weighted_Dirac_jet_with_exp_minus_one_third_height pt (fun z=>‖pt z‖) s L V γ h K kn far clock
  have actual : Tendsto (fun z i j=>g (pt z) i j) f (𝓝 actualSpinIdentitySlots) ∧
      ∀ᶠz in f,L (pt z)^2*actualNativeMetricAxisJetCost g (pt z)≤(3*K^2*(K+4*K^4))*Real.exp (-(1/3:ℝ)*s z) := by
    apply stock
    filter_upwards [phys,graph] with z native gr
    obtain ⟨lp,ld,ln,ldOne,pr⟩:=native
    refine ⟨gr.1,ld,gr.2.1,fun i j=>(pr i j).1,
      fun i j=>actual_horizontal_graph_metric_differentiable_from_its_own_rank_one_germ gr lp ld i j (pr i j).1,
      ln.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      fun k=>(ldOne k).trans (enlarge _ _),fun i=>(gr.2.2.1 i).trans (widen _ _),
      fun i k=>(gr.2.2.2 i k).trans (widen _ _),fun i j=>(pr i j).2.1.trans (enlarge _ _),
      fun i j k=>((pr i j).2.2 k).trans (enlarge _ _)⟩
  exact ⟨actual.1,_,by positivity,actual.2⟩

#print axioms actual_horizontal_graph_metric_differentiable_from_its_own_rank_one_germ
#print axioms the_measured_H_with_its_actual_weak_horizontal_graph_produces_the_whole_integrable_Dirac_metric_jet
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin