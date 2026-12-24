import TOD2_CORNER_GNC_ACTUAL_TRANSVERSE_PHASE_FROM_SHARED_FACE_R4
import TOD2_CORNER_GNC_ACTUAL_SAME_SCREEN_GRADIENT_PRODUCER_R2
import TOD2_CORNER_GNC_ACTUAL_LABEL_DERIVATIVE_HAS_NO_NORMAL_LOSS
import TOD2_CORNER_GNC_ACTUAL_TRANSITION_READS_NEW_PHYSICAL_OPEN_SIDE

/-! The gradient in the genuine transition is produced by the two
physical angular coefficients and the original axis scale jet.
The exact transition endpoint in the overlapping physical region is
recovered from the shared face, without a separate phase-match premise. -/
namespace EMClassification.WedgeEdge
open Set Filter Function GeodesicPath ClassificationInput
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
local notation "E" => SpaceTimeModel
local notation "Y" => (Fin 2→ℝ)

def gncActualReadScaleScreenComponent (c:E→ℝ) (i:Fin 2) (z:E) : ℝ :=
  fderiv ℝ (c∘gncActualCutLabel) z
    (gncActualLinearScreen (fun j=>if j=i then 1 else 0))

def gncActualProducedScaleScreenGradient (c:E→ℝ) (Γ:Fin 2→Fin 2→E→ℝ)
    (i:Fin 2) (z:E) : ℝ :=
  gncActualScreenTwoGradient (fun j k=>Γ j k z)
    (fun j=>gncActualReadScaleScreenComponent c j z) i

theorem gnc_actual_produced_scale_screen_gradient_is_smooth
    (c:E→ℝ) (Γ:Fin 2→Fin 2→E→ℝ) (z:E)
    (C:ContDiffAt ℝ ∞ c (gncActualCutLabel z))
    (G:∀i j,ContDiffAt ℝ ∞ (Γ i j) z)
    (S:Γ 1 0 z=Γ 0 1 z) (P:∀v:Y,v≠0→0<gncActualAxisAngularBilinear (fun i j=>Γ i j z) v v) :
    ∀i,ContDiffAt ℝ ∞ (gncActualProducedScaleScreenGradient c Γ i) z := by
  have B : ContDiffAt ℝ ∞ (c∘gncActualCutLabel) z :=
    C.comp z gncActualLinearCutLabel.contDiff.contDiffAt
  have D (i:Fin 2) : ContDiffAt ℝ ∞ (gncActualReadScaleScreenComponent c i) z :=
    (B.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact gnc_actual_real_label_screen_gradient_is_smooth_in_same_value_and_jet Γ _ z G D
    (gnc_actual_same_positive_screen_two_determinant_pos _ S P).ne'

theorem gnc_actual_physical_label_produces_exact_comparison_launch
    (κ P κ' P':ℝ) (f f':E→ℝ) (h h':Fin 2→E→ℝ) (γ γ':Fin 2→Fin 2→E→ℝ)
    (c:E→ℝ) (Γ:Fin 2→Fin 2→E→ℝ)
    (x:E) (B0:axisRead 1 x=0) (C:0<c (gncActualCutLabel x))
    (CD:DifferentiableAt ℝ c (gncActualCutLabel x))
    (S:Γ 1 0 x=Γ 0 1 x) (pos:∀v:Y,v≠0→
      0<gncActualAxisAngularBilinear (fun i j=>Γ i j x) v v)
    (old new:E→E) (F:Cov2) :
    let c₀:=c∘gncActualCutLabel
    let d:=gncActualProducedScaleScreenGradient c Γ
    let y:=gncActualVertexTransitionBase (fun z=>(c₀ z)⁻¹) x
    (∀i j,Γ i j x=gncActualCompletedCornerCoefficient κ P (γ i j) y) →
    DifferentiableAt ℝ old y → DifferentiableAt ℝ new x →
    (∀ᶠ z in 𝓝 x,axisRead 1 z=0→
      new z=old (gncActualVertexTransitionBase (fun u=>(c₀ u)⁻¹) z)) →
    Surjective (fderiv ℝ old y) →
    (∀u v,immersionMetric F old y u v=chartB (gncActualCompletedMetricMatrix κ P f h γ) y u v) →
    (∀u v,immersionMetric F new x u v=chartB (gncActualCompletedMetricMatrix κ' P' f' h' γ') x u v) →
      ∀ B:ℝ,stateMap old (y,B • gncActualVertexTransitionW c₀ d Γ x)=stateMap new (x,B • eAxis 1) := by
  intro c₀ d y GG OD ND eq J vals vals'
  let δ:Y→L[ℝ]ℝ:=(fderiv ℝ c₀ x).comp gncActualLinearScreen
  obtain ⟨cd,D₀,_,Ds⟩:=gnc_actual_label_only_true_derivative_is_a_pure_screen_differential c x CD
  have GR : ∀v:Y,gncActualAxisAngularBilinear (fun i j=>Γ i j x) (fun i=>d i x) v=δ v :=
    gnc_actual_same_physical_screen_gradient_reads_exact_dc _ δ S pos
  exact gnc_actual_original_axis_germ_produces_exact_corrected_transverse_launch
    κ P κ' P' f f' h h' γ γ' c₀ d Γ x B0 C cd δ D₀ (fun z=>Ds z) GR pos
    old new F GG OD ND eq J vals vals'

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem gnc_actual_two_completed_rooms_overlap_from_same_physical_axis_germ
    (H:ClassificationInput (M:=M) (S:=S))
    (κ P κ' P':ℝ) (f f':E→ℝ) (h h':Fin 2→E→ℝ) (γ γ':Fin 2→Fin 2→E→ℝ)
    (c:E→ℝ) (Γ:Fin 2→Fin 2→E→ℝ)
    (x:E) (B0:axisRead 1 x=0) (C:0<c (gncActualCutLabel x))
    (CD:DifferentiableAt ℝ c (gncActualCutLabel x))
    (S:Γ 1 0 x=Γ 0 1 x) (pos:∀v:Y,v≠0→
      0<gncActualAxisAngularBilinear (fun i j=>Γ i j x) v v)
    {O O':Set E} {p p':E} (B:ℝ) :
    let G:=gncActualCompletedMetricMatrix κ P f h γ
    let G':=gncActualCompletedMetricMatrix κ' P' f' h' γ'
    let c₀:=c∘gncActualCutLabel
    let d:=gncActualProducedScaleScreenGradient c Γ
    let y:=gncActualVertexTransitionBase (fun z=>(c₀ z)⁻¹) x
    let uo:GeodesicState:=(y,B • gncActualVertexTransitionW c₀ d Γ x)
    let un:GeodesicState:=(x,B • eAxis 1)
    ∀ (L:ActualCompletedTransverseRoom H G O) (R:ActualCompletedTransverseRoom H G' O')
      (Ao:ActualChartIVP G O p) (An:ActualChartIVP G' O' p'),
      L.p=R.p →
      (∀i j,Γ i j x=gncActualCompletedCornerCoefficient κ P (γ i j) y) →
      (∀ᶠ z in 𝓝 x,axisRead 1 z=0→
        R.f z=L.f (gncActualVertexTransitionBase (fun u=>(c₀ u)⁻¹) z)) →
      Surjective (fderiv ℝ L.f y) →
      uo∈Ao.domain → un∈An.domain → RegularSpray G' O' →
      (∀t∈Ioc (0:ℝ) 1,(Ao.unitArc uo t).1∈L.positive) →
      (∀t∈Icc (0:ℝ) 1,x+t • (B • eAxis 1)∈O') →
      (∀t∈Ioc (0:ℝ) 1,x+t • (B • eAxis 1)∈R.positive) →
      L.originalPoint (Ao.exp uo)=R.originalPoint (x+B • eAxis 1) := by
  intro G G' c₀ d y uo un L R Ao An Ap GG eq surj AoD AnD reg OP RN NP
  have ND:∀t∈Ioc (0:ℝ) 1,(An.unitArc un t).1∈R.positive := by
    have V := (gnc_actual_new_affine_B_line_is_its_own_chosen_unit_arc
      κ' P' f' h' γ' x B An reg AnD RN).1
    intro t ht
    rw [V t ⟨ht.1.le,ht.2⟩]
    exact NP t ht
  have yO:y∈O := by
    have C := (Ao.unitArc_true AoD 0 ⟨by norm_num,zero_le_one⟩).1
    rwa [Ao.unitArc_zero] at C
  have xO:x∈O' := by simpa only [zero_smul,add_zero] using RN 0 ⟨le_rfl,zero_le_one⟩
  have yQ:y∈closure L.positive := by
    have C:= L.true_unit_arc_stays_in_closure_of_same_positive_room Ao AoD OP 0 ⟨le_rfl,zero_le_one⟩
    rwa [Ao.unitArc_zero] at C
  have xQ:x∈closure R.positive := by
    have C:= R.true_unit_arc_stays_in_closure_of_same_positive_room An AnD ND 0 ⟨le_rfl,zero_le_one⟩
    rwa [An.unitArc_zero] at C
  have Yo : ContDiffAt ℝ ∞ L.f y := (L.smooth y yO).contDiffAt (L.openO.mem_nhds yO)
  have Xo : ContDiffAt ℝ ∞ R.f x := (R.smooth x xO).contDiffAt (R.openO.mem_nhds xO)
  let F:=coordTensor H.g L.p
  have hYo : MetricConnectionAt F (L.f y) :=
    actualMetricConnectionAt H.g H.g_smooth H.lorentz L.p _ (L.intoSource yO)
  have hXo : MetricConnectionAt F (R.f x) := by
    rw [show F=coordTensor H.g R.p from congrArg (coordTensor H.g) Ap]
    exact actualMetricConnectionAt H.g H.g_smooth H.lorentz R.p _ (R.intoSource xO)
  have a := gnc_actual_closed_side_reads_same_open_metric_pair G F L.f L.positive y yQ
    (Yo.of_le (by simp)) (L.lc y yO) hYo L.exactPull
  have b := gnc_actual_closed_side_reads_same_open_metric_pair G' F R.f R.positive x xQ
    (Xo.of_le (by simp)) (R.lc x xO) hXo
    (fun z Z u v=>by
      rw [show F=coordTensor H.g R.p from congrArg (coordTensor H.g) Ap]
      exact R.exactPull z Z u v)
  have J : stateMap L.f uo=stateMap R.f un :=
    gnc_actual_physical_label_produces_exact_comparison_launch
      κ P κ' P' f f' h h' γ γ' c Γ x B0 C CD S pos L.f R.f F
      GG (Yo.differentiableAt (by simp)) (Xo.differentiableAt (by simp)) eq surj a b B
  have K : L.launch uo=R.launch un := by
    change phaseOut L.p (stateMap L.f uo)=phaseOut R.p (stateMap R.f un)
    rw [J,Ap]
  exact gnc_actual_completed_transition_identifies_original_open_point_of_new_affine_lift
    H κ' P' f' h' γ' L Ao uo AoD OP x B R An reg AnD RN NP K

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_produced_scale_screen_gradient_is_smooth
#print axioms EMClassification.WedgeEdge.gnc_actual_physical_label_produces_exact_comparison_launch
#print axioms EMClassification.WedgeEdge.gnc_actual_two_completed_rooms_overlap_from_same_physical_axis_germ
