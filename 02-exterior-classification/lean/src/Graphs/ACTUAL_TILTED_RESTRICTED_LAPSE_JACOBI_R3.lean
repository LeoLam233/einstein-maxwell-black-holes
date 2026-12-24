import TOD4_GRAPH_ACTUAL_NATIVE_NORMAL_GEOMETRIC_WINDOW
import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART
import TOD4_GRAPH_ACTUAL_TILTED_SAME_H_K_LAPSE_SMOOTH
import TOD4_GRAPH_ACTUAL_NATIVE_SPATIAL_JACOBI_SMOOTH_PRICES
import TOD4_GRAPH_ACTUAL_NATIVE_JACOBI_RETURN_TO_TILTED_CHART_R2

/-! Every actual smooth spacelike maximal tilted patch satisfies
the true signed restricted Killing-lapse equation, including
at a zero of that lapse. Both charts describe the same j,n. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 3100000 in
theorem actualGraph_true_same_tilted_patch_restricted_Killing_lapse_Jacobi
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (T : SpaceTimeModel→SpaceTimeModel)
    (U : Set SpaceTimeModel) (O : Set SpaceModel) (Uo : IsOpen U) (Oo : IsOpen O)
    (x : SpaceModel) (X : x∈O) (J : MapsTo j O U)
    (dim : Module.finrank ℝ SpaceTimeModel=4)
    (g : ∀ i k,ContDiffOn ℝ ∞ (fun y=>G y i k) U)
    (sym : ∀ y i k,G y i k=G y k i) (det : ∀ y∈U,(G y).det≠0)
    (ng : ∀ y∈U,∀ v,(∀ w,chartB G y w v=0)→v=0)
    (jc : ContDiffOn ℝ ∞ j O) (nc : ContDiffOn ℝ ∞ n O) (tc : ContDiffOn ℝ ∞ T U)
    (TK : normKillingNear G T (j x))
    (ortho : ∀ y∈O,∀ a,chartB G (j y) (n y) (fderiv ℝ j y a)=0)
    (unit : ∀ y∈O,chartB G (j y) (n y) (n y)= -1)
    (hp : ∀ y∈O,0<(actualGraphImmersionNativeH G j y).det)
    (P : ∀ a : Tangent,a≠0→0<spinPhysicalQuadratic (actualGraphImmersionNativeH G j x) a)
    (maximal : ∀ y∈O,actualGraphImmersionMaximalGauge G j n y=0) :
    actualGraphNativeWrittenLaplacian (actualGraphImmersionNativeH G j)
      (fun z=>-graphWrittenPair G j n (T∘j) z) x=
      (-chartB G (j x) (n x) (T (j x)))*actualGraphRestrictedKillingPotential G j n x := by
  have met (z : SpaceTimeModel) (Z : z∈U) : MetricConnectionAt G z :=
    actual_genericChartMetricConnectionAt G U Uo g sym det z Z
  have jet (z : SpaceTimeModel) (Z : z∈U) : MetricJetAt G z :=
    fun i k=>((g i k).contDiffAt (Uo.mem_nhds Z)).differentiableAt (by simp)
  have ambient : ∀ᶠ z in 𝓝 (j x),MetricConnectionAt G z :=
    (Uo.eventually_mem (J X)).mono (fun _ Z=>met _ Z)
  obtain ⟨F,FC,F₀,H₀,dH,Fwindow⟩ := actualGraph_native_normal_geometric_window_preserves_same_induced_chart
    G j n x O Oo X jc (jet _ (J X)) (met _ (J X)) (unit x X) (ortho x X) (ng _ (J X)) P
  let W : Set SpaceModel := F ⁻¹' O ∩ {y | (actualSpatialJacobian F y).det≠0}
  have Wo : IsOpen W := (Oo.preimage FC.continuous).inter ((isOpen_ne (x:=(0:ℝ))).preimage
    (continuous_iff_continuousAt.mpr (fun y=>actual_spatial_jacobian_det_continuousAt F y (FC.contDiffAt.of_le (by simp)))))
  have W₀ : (0:SpaceModel)∈W := Fwindow.self_of_nhds
  let k := j∘F
  let N := n∘F
  let h := actualGraphImmersionNativeH G j
  let H := actualGraphImmersionNativeH G k
  let q := fun y=>-graphWrittenPair G j n (T∘j) y
  let q' := fun y=>-graphWrittenPair G k N (T∘k) y
  have jw : MapsTo k W U := fun _ Y=>J Y.1
  have Fw : MapsTo F W O := fun _ Y=>Y.1
  have kc : ContDiffOn ℝ ∞ k W := jc.comp FC.contDiffOn Fw
  have Nc : ContDiffOn ℝ ∞ N W := nc.comp FC.contDiffOn Fw
  have j₂ (y : SpaceModel) (Y : y∈W) : ContDiffAt ℝ 2 j (F y) :=
    (jc.contDiffAt (Oo.mem_nhds Y.1)).of_le (by simp)
  have f₂ (y : SpaceModel) : ContDiffAt ℝ 2 F y := FC.contDiffAt.of_le (by simp)
  have near (y : SpaceModel) (Y : y∈W) :
      ∀ᶠ z in 𝓝 y,DifferentiableAt ℝ F z ∧ DifferentiableAt ℝ j (F z) :=
    (Wo.eventually_mem Y).mono (fun z Z=>⟨FC.differentiable (by simp) z,
      (j₂ z Z).differentiableAt (by decide)⟩)
  have d (y : SpaceModel) (Y : y∈W) :
      fderiv ℝ k y=(fderiv ℝ j (F y)).comp (fderiv ℝ F y) :=
    (HasFDerivAt.comp (f:=F) (g:=j) y (near y Y).self_of_nhds.2.hasFDerivAt
      (near y Y).self_of_nhds.1.hasFDerivAt).fderiv
  have O' (y : SpaceModel) (Y : y∈W) (a : SpaceModel) :
      chartB G (k y) (N y) (fderiv ℝ k y a)=0 := by
    rw [d y Y]
    exact ortho (F y) Y.1 (fderiv ℝ F y a)
  have Hpos (y : SpaceModel) (Y : y∈W) : 0<(H y).det := by
    have Hpy := (actualGraph_true_induced_h_K_read_same_spatial_rechart
      G j n F y (j₂ y Y) (f₂ y) (near y Y) (ortho (F y) Y.1)).1
    have A : (H y).det=(actualSpatialJacobian F y).det^2*(h (F y)).det := by
      change H y=actualNativeSpatialMetricPull h F y at Hpy
      rw [Hpy]
      unfold actualNativeSpatialMetricPull actualSpatialJacobian
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
      ring
    rw [A]
    exact mul_pos (sq_pos_of_ne_zero Y.2) (hp (F y) Y.1)
  have max' (y : SpaceModel) (Y : y∈W) : actualGraphImmersionMaximalGauge G k N y=0 :=
    (actualGraph_same_true_maximal_condition_under_spatial_rechart G j n F y (met _ (jw Y))
      (j₂ y Y) (f₂ y) (near y Y) (ortho (F y) Y.1) (hp (F y) Y.1).ne' Y.2).trans (maximal (F y) Y.1)
  have sqc : ContDiffOn ℝ ∞ (graphWrittenPair G k N (T∘k)) W :=
    actualGraph_same_restricted_killing_lapse_smooth G k N T U W jw g kc Nc tc
  have cq : ContDiffOn ℝ ∞ q' W := sqc.neg
  obtain ⟨hC,Kc⟩ := actualGraph_same_ambient_induced_metric_and_shape_smooth G k N U W Uo Wo jw g det kc Nc
  have atW := Wo.mem_nhds W₀
  have K0 (a b : SpaceModel) :
      DifferentiableAt ℝ (fun y=>actualGraphImmersionNativeKField G k N y a b) 0 :=
    ((Kc a b).contDiffAt atW).differentiableAt (by simp)
  have Γ0 (a b : SpaceModel) : DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma H y a b) 0 :=
    ((actualGraph_native_spatial_connection_smooth H W Wo hC (fun y Y=>(Hpos y Y).ne') a b).contDiffAt atW).differentiableAt (by simp)
  have HH := actualGraph_native_same_raised_gradient_and_current_smooth H q' W Wo hC Hpos cq
  have qs' : ContDiffOn ℝ ∞ (fderiv ℝ (graphWrittenPair G k N (T∘k))) W :=
    sqc.fderiv_of_isOpen Wo (by simp)
  have q0 (i : Ix3) : DifferentiableAt ℝ
      (fun y=>fderiv ℝ (graphWrittenPair G k N (T∘k)) y (endUnitAxis i)) 0 := by
    have Qi : ContDiffOn ℝ ∞ (fun y=>fderiv ℝ (graphWrittenPair G k N (T∘k)) y (endUnitAxis i)) W :=
      qs'.clm_apply contDiffOn_const
    exact (Qi.contDiffAt atW).differentiableAt (by simp)
  have k₀ : k 0=j x := congrArg j F₀
  have jq : actualHorizontalIntrinsicLaplacian H q' 0=
      (-chartB G (k 0) (N 0) (T (k 0)))*actualGraphRestrictedKillingPotential G k N 0 :=
    actualGraph_true_native_normal_chart_Jacobi G k N T W Wo 0 W₀ dim
      (fun y Y=>met _ (jw Y)) (fun y Y=>jet _ (jw Y)) (k₀.symm ▸ ambient)
      (fun y Y=>ng _ (jw Y)) kc Nc
      (fun y Y=>(tc.contDiffAt (Uo.mem_nhds (jw Y))).differentiableAt (by simp))
      ((tc.contDiffAt (Uo.mem_nhds (jw W₀))).of_le (by simp)) (k₀.symm ▸ TK)
      O' (fun y Y=>unit (F y) Y.1) hC (fun y Y=>(Hpos y Y).ne') H₀ dH Γ0 K0
      ((Wo.eventually_mem W₀).mono (fun y Y=>max' y Y)) q0
  have Hs : ∀ᶠ y in 𝓝 (0:SpaceModel),(H y).transpose=H y := (Wo.eventually_mem W₀).mono (fun y Y=>by
    ext i k'
    exact (met _ (jw Y)).symm _ _)
  have qn : actualGraphNativeWrittenLaplacian H q' 0=
      (-chartB G (k 0) (N 0) (T (k 0)))*actualGraphRestrictedKillingPotential G k N 0 := by
    rw [actualGraph_same_native_and_intrinsic_laplacian H q' 0 (Hpos 0 W₀)
      (fun i k=>((hC i k).contDiffAt atW).differentiableAt (by simp)) Hs
      (fun i=>((HH.1 i).contDiffAt atW).differentiableAt (by simp))]
    exact jq
  have oq : ContDiffOn ℝ ∞ q O :=
    (actualGraph_same_restricted_killing_lapse_smooth G j n T U O J g jc nc tc).neg
  have oh := (actualGraph_same_ambient_induced_metric_and_shape_smooth G j n U O Uo Oo J g det jc nc).1
  have oc := (actualGraph_native_same_raised_gradient_and_current_smooth h q O Oo oh hp oq).2
  have result := actualGraph_normal_chart_Jacobi_returns_to_same_tilted_graph G j n T F 0
    (Eventually.of_forall f₂) ((Wo.eventually_mem W₀).mono (fun y Y=>j₂ y Y))
    ((Wo.eventually_mem W₀).mono (fun y Y=>ortho (F y) Y.1))
    ((Wo.eventually_mem W₀).mono (fun y Y=>⟨Y.2,hp (F y) Y.1⟩))
    ((Wo.eventually_mem W₀).mono (fun y Y=>
      (oq.contDiffAt (Oo.mem_nhds Y.1)).differentiableAt (by simp)))
    (fun i=>((oc i).contDiffAt (Oo.mem_nhds W₀.1)).differentiableAt (by simp)) qn
  rw [F₀] at result
  exact result

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_same_tilted_patch_restricted_Killing_lapse_Jacobi
