import C30RLead14MaximalWeakLawR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_LIMIT_MAXIMAL_GAUGE_NEEDS_PRESSURE_ONLY_ON_ITS_OWN_PHYSICAL_GRAPH_R2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap MeasureTheory TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The displayed slope is the genuine continuous dual-coordinate map,
so the displayed full jet is smooth on the same true graph room. -/
def c30rLead14OriginalWrittenSlopeCLM : (SpaceModel→L[ℝ]ℝ)→L[ℝ]SpaceModel :=
  LinearMap.mkContinuous
    { toFun := horizonWrittenDualVector
      map_add' := fun a b => by
        simpa only [one_smul] using horizon_written_dual_vector_add_smul a b 1 1
      map_smul' := fun a b => by
        change horizonWrittenDualVector (a • b)=a • horizonWrittenDualVector b
        simpa only [zero_smul,add_zero] using horizon_written_dual_vector_add_smul b 0 a 0 }
    1 (fun z=>by change ‖horizonWrittenDualVector z‖≤1*‖z‖; rw [horizon_written_dual_vector_norm,one_mul])

theorem c30rLead14_true_full_jet_is_smooth_where_its_graph_is
    (w : SpaceModel→ℝ) (O : Set SpaceModel) (Oo : IsOpen O) (ws : ContDiffOn ℝ ∞ w O) :
    ContDiffOn ℝ ∞ (actualGraphFullJetDisplay w) O := by
  let D := c30rLead14OriginalWrittenSlopeCLM
  have h : ContDiffOn ℝ ∞ (fun q=>D (fderiv ℝ w q)) O :=
    D.contDiff.comp_contDiffOn (ws.fderiv_of_isOpen Oo (m:=∞) (by simp))
  exact contDiffOn_id.prodMk (ws.prodMk h)

set_option maxHeartbeats 0 in
/-- Classical maximality of a true tilt implies precisely the weak law
with the nonstationary lower source used by R11. Only positivity on
the actual graph is needed; the ambient domain of its real unit normal
and all proofs of differentiability are derived in this theorem. -/
theorem c30rLead14_actual_maximal_tilted_graph_pays_the_same_native_weak_tests
    (G : Cov2) (w : SpaceModel→ℝ) (O : Opens SpaceModel)
    (W : Set SpaceTimeModel) (Wo : IsOpen W)
    (wS : ContDiffOn ℝ ∞ w O)
    (gS : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) W)
    (gSym : ∀ y∈W,(G y).transpose=G y) (gDet : ∀ y∈W,(G y).det<0)
    (conn : ∀ y∈W,MetricConnectionAt G y)
    (V : SpaceTimeModel→SpaceTimeModel) (C : ChartCone G W V)
    (surf : MapsTo (actualStationaryGraphWrittenInclusion w) O W) :
    let j := actualStationaryGraphWrittenInclusion w
    let p := actualGraphVerticalPhysicalSlope w
    let N := stationaryGraphNormalCoord G p
    (∀ x∈O,0<stationaryGraphPressure G p (j x)) →
    (∀ x∈O,actualGraphImmersionMaximalGauge G j (N∘j) x=0) →
    ∀ φ,SmoothLocalTest O φ →
      (∫ y,stationaryGraphWeakIntegrand
        (fun y l=>actualGraphVerticalFrozenJetFlux G l.succ (actualGraphFullJetDisplay w y))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay w) φ y)=0 := by
  intro j p N positive geom φ test
  let F (i : Ix3) := actualGraphVerticalFrozenJetFlux G i.succ
  let B := actualGraphVerticalOriginalLowerSource G
  let J := actualGraphFullJetDisplay w
  let Oo := O.isOpen
  obtain ⟨U,Uo,UW,ubase,jU,pressure,NS⟩ :=
    actualGraph_the_positive_pressure_of_the_true_limit_owns_its_open_ambient_chart_and_actual_extended_normal
      G w O W Oo Wo wS gS (fun y Y=>(gDet y Y).ne) surf positive
  have CU : ChartCone G U V :=
    ⟨(fun y Y=>C.metric y (UW Y)),(fun z Z=>C.spray z (UW Z)),C.continuous.mono UW,
      (fun y Y=>C.time y (UW Y)),(fun y Y=>C.perp y (UW Y))⟩
  have dU : ContDiffOn ℝ ∞ (fderiv ℝ w) O := wS.fderiv_of_isOpen Oo (m:=∞) (by simp)
  have pS (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>p y i) U := by
    have E : EqOn (fun y=>p y i)
        ((fun x=>(fderiv ℝ w x) (endUnitAxis i))∘(fun y : SpaceTimeModel=>(actualAxisRepack y).2)) U :=
      fun y _=>actualGraph_same_regraph_actual_slope_in_Appendix_axis w (actualAxisRepack y).2 i
    exact (((dU.clm_apply contDiffOn_const).comp
       (contDiff_snd.comp actualAxisRepack.contDiff).contDiffOn ubase)).congr E
  have invS (i l : Ix4) : ContDiffOn ℝ ∞ (fun y=>(G y)⁻¹ i l) U :=
    actualMatrix_inverse_coefficient_contDiffOn U G (fun i l=>(gS i l).mono UW)
      (fun y Y=>(gDet y (UW Y)).ne) i l
  have Jj : ContDiffOn ℝ ∞ j O :=
    actualAxisRepack.symm.contDiff.contDiffOn.comp (wS.prodMk contDiffOn_id) (fun _ _=>mem_univ _)
  have JS : ContDiffOn ℝ ∞ J O := c30rLead14_true_full_jet_is_smooth_where_its_graph_is w O Oo wS
  have Q (y : SpaceTimeModel) (Y : y∈U) : ((G y)⁻¹).transpose=(G y)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,gSym y (UW Y)]
  have unit (y : SpaceTimeModel) (Y : y∈U) : chartB G y (N y) (N y)= -1 :=
    actualGraph_written_same_physical_normal_is_unit G p y (gSym y (UW Y))
      (isUnit_iff_ne_zero.mpr (gDet y (UW Y)).ne) (Q y Y) (pressure y Y)
  have orth (x : SpaceModel) (X : x∈O) :
      ∀ a,chartB G (j x) (N (j x)) (fderiv ℝ j x a)=0 :=
    (actualGraph_same_tilted_vertical_pressure_pays_the_unit_normal_and_orthogonality_of_the_true_height
      G w x ((wS.contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)) (gSym _ (surf X))
      (isUnit_iff_ne_zero.mpr (gDet _ (surf X)).ne) (Q _ (jU X)) (positive x X)).2
  have Fcts (x : SpaceModel) (X : x∈O) :
      (∀ i,ContDiffAt ℝ ∞ (F i) (J x)) ∧ ContDiffAt ℝ ∞ B (J x) := by
    obtain ⟨Jroom,JP,FS,BS⟩ := actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
      G W Wo gS gDet w x (surf X) (positive x X)
    exact ⟨(fun i=>(FS i.succ).contDiffAt (Jroom.isOpen.mem_nhds JP)),BS.contDiffAt (Jroom.isOpen.mem_nhds JP)⟩
  have FC (i : Ix3) : ContDiffOn ℝ ∞ (F i∘J) O := by
    intro x X
    exact (((Fcts x X).1 i).comp x (JS.contDiffAt (Oo.mem_nhds X))).contDiffWithinAt
  have BC : ContDiffOn ℝ ∞ (B∘J) O := by
    intro x X
    exact ((Fcts x X).2.comp x (JS.contDiffAt (Oo.mem_nhds X))).contDiffWithinAt
  have R (x : SpaceModel) (X : x∈O) :
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (F i∘J) x)=B (J x) := by
    have ux : j x∈U := jU X
    have wx := (wS.contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)
    have w2 := (dU.contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)
    have JP : ContDiffAt ℝ (1+1) j x := (Jj.contDiffAt (Oo.mem_nhds X)).of_le (by simp)
    have PP (a : SpaceModel) (a0 : a≠0) : 0<endMatrixPair (actualGraphImmersionNativeH G j x) a a :=
      actualGraph_the_original_written_chart_cone_pays_strict_positivity_of_the_same_tilted_graph_tangents
        G U V CU w x wx ux (N (j x)) (unit _ ux) (orth x X) a a0
    have zU := Uo.mem_nhds ux
    have eq := actualGraph_the_true_ambient_unit_extension_normal_divergence_is_the_own_native_immersion_maximal_gauge
      G j N x (conn _ (surf X)) JP ((NS.contDiffAt zU).differentiableAt (by simp))
      ((Uo.eventually_mem ux).mono unit) ((Oo.eventually_mem X).mono orth)
      (actualGraph_a_true_strict_positive_spatial_quadratic_form_has_its_own_nonsingular_matrix _ PP)
    have div : chartVectorDivergence G N (j x)=0 := eq.trans (geom x X)
    have gg : MetricJetAt G (j x) := fun i l=>((gS i l).contDiffAt (Wo.mem_nhds (surf X))).differentiableAt (by simp)
    have gi : MetricJetAt (fun y=>(G y)⁻¹) (j x) :=
      fun i l=>((invS i l).contDiffAt zU).differentiableAt (by simp)
    have ff (i : Ix3) : DifferentiableAt ℝ (F i) (J x) := ((Fcts x X).1 i).differentiableAt (by simp)
    have pd (i : Ix3) : DifferentiableAt ℝ (fun y=>p y i) (j x) :=
      ((pS i).contDiffAt zU).differentiableAt (by simp)
    have rr := (c30rLead14_true_tilted_residual_iff_its_written_normal_divergence G w x wx w2
      gg (gSym _ (surf X)) (gDet _ (surf X)) gi pd (positive x X) ff).2 div
    have law := actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation F B w x wx w2 ff
    rw [rr] at law
    exact sub_eq_zero.mp law.symm
  exact c30rLead14_same_classical_graph_law_has_its_exact_compact_weak_form O
    (fun y i=>F i (J y)) (B∘J) FC BC R φ test

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_actual_maximal_tilted_graph_pays_the_same_native_weak_tests
