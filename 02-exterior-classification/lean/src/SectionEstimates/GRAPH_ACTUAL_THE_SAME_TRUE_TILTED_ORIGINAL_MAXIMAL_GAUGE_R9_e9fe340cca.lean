import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_CHART_UNIT_NORMAL_DIVERGENCE_IS_THE_ORIGINAL_IMMERSION_MAXIMAL_GAUGE_R5
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_TILTED_HEIGHT_NORMAL_IS_ORTHOGONAL_AND_ITS_PRESSURE_IS_THE_UNIT_PRICE_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_PHYSICAL_EXTENDED_GRAPH_NORMAL_IS_FULLY_SMOOTH_THROUGHOUT_ITS_TRUE_PRESSURE_ROOM_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_TILTED_MAXIMAL_RESIDUAL_IS_ZERO_DIVERGENCE_OF_ITS_OWN_EXTENSION_NORMAL_R2
import TOD4_TOD5_GRAPH_ACTUAL_A_TRUE_WRITTEN_CHART_CONE_PAYS_STRICT_POSITIVITY_OF_THE_SAME_TILTED_IMMERSION
import TOD4_TOD5_GRAPH_ACTUAL_EACH_TRUE_TILTED_HEIGHT_HAS_ITS_OWN_OPEN_POSITIVE_JET_FOR_THE_FULL_PHYSICAL_FLUX_R6

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_a_true_strict_positive_spatial_quadratic_form_has_its_own_nonsingular_matrix
    (h : Matrix Ix3 Ix3 ℝ) (P : ∀ v : SpaceModel,v≠0→0<endMatrixPair h v v) :
    IsUnit h.det := by
  apply (Matrix.isUnit_iff_isUnit_det h).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b E
  let v : SpaceModel := WithLp.toLp 2 (a-b)
  have Z : h *ᵥ (fun i=>v i)=0 := by
    change h *ᵥ (a-b)=0
    rw [Matrix.mulVec_sub,E,sub_self]
  have R : endMatrixPair h v v=0 := by
    have H : endMatrixPair h v v=∑ i : Ix3,(h *ᵥ (fun j=>v j)) i*v i := by
      unfold endMatrixPair
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mulVec,dotProduct,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [H,Z]
    simp
  have v0 : v=0 := by by_contra H; exact (P v H).ne' R
  funext i
  have W : a i-b i=0 := congrArg (fun x : SpaceModel=>x i) v0
  exact sub_eq_zero.mp W

set_option maxHeartbeats 8800000 in
/-- Starting from the true smooth tilted height satisfying
its own physical jet law, reconstruct the original unit
normal and its induced positive metric, then recover the
same actual maximal gauge. This is the geometry needed by
the original stationary zero-lapse orbit, without a
separately postulated equation on the limiting graph. -/
theorem actualGraph_the_real_tilted_limit_of_the_original_nonstationary_law_gets_maximal_gauge_from_its_own_cone_and_full_jet_room
    (G : Cov2) (u : SpaceModel→ℝ) (O : Set SpaceModel) (U : Set SpaceTimeModel)
    (Oo : IsOpen O) (Uo : IsOpen U)
    (uS : ContDiffOn ℝ ∞ u O)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (gSym : ∀ y∈U,(G y).transpose=G y) (gDet : ∀ y∈U,(G y).det<0)
    (conn : ∀ y∈U,MetricConnectionAt G y)
    (base : MapsTo (fun y : SpaceTimeModel=>(actualAxisRepack y).2) U O)
    (surf : MapsTo (actualStationaryGraphWrittenInclusion u) O U)
    (V : SpaceTimeModel→SpaceTimeModel) (C : ChartCone G U V) :
    let j := actualStationaryGraphWrittenInclusion u
    let p := actualGraphVerticalPhysicalSlope u
    let N := stationaryGraphNormalCoord G p
    let F := fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ
    (∀ y∈U,0<stationaryGraphPressure G p y) →
    (∀ x∈O,actualGraphTiltedWrittenJetResidual F (actualGraphVerticalOriginalLowerSource G)
      (actualGraphFullJetDisplay u x) (graphCoreHessian u x)=0) →
    ContDiffOn ℝ ∞ N U ∧
      ∀ x∈O,chartB G (j x) (N (j x)) (N (j x))= -1 ∧
        (∀ v,chartB G (j x) (N (j x)) (fderiv ℝ j x v)=0)∧
        (∀ v : SpaceModel,v≠0→0<endMatrixPair (actualGraphImmersionNativeH G j x) v v) ∧
        actualGraphImmersionMaximalGauge G j (N∘j) x=0 := by
  intro j p N F press Law
  have dU : ContDiffOn ℝ ∞ (fderiv ℝ u) O := uS.fderiv_of_isOpen Oo (m:=∞) (by simp)
  have pS (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>p y i) U := by
    have P (x : SpaceModel) :
        horizonWrittenDualVector (fderiv ℝ u x) i=(fderiv ℝ u x) (endUnitAxis i) := by
      exact actualGraph_same_regraph_actual_slope_in_Appendix_axis u x i
    have XX : EqOn (fun y=>p y i)
        ((fun x=>(fderiv ℝ u x) (endUnitAxis i))∘(fun y : SpaceTimeModel=>(actualAxisRepack y).2)) U :=
      fun y _=>P (actualAxisRepack y).2
    exact (((dU.clm_apply contDiffOn_const).comp
      (contDiff_snd.comp actualAxisRepack.contDiff).contDiffOn base)).congr XX
  have invS (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>(G y)⁻¹ i j) U :=
    actualMatrix_inverse_coefficient_contDiffOn U G gS (fun y Y=>(gDet y Y).ne) i j
  have NS : ContDiffOn ℝ ∞ N U :=
    actualGraph_the_written_same_normal_is_smooth_on_its_own_bare_positive_pressure_room
      G p U gS pS (fun y Y=>(gDet y Y).ne) press
  have jS : ContDiffOn ℝ ∞ j O :=
    actualAxisRepack.symm.contDiff.contDiffOn.comp (uS.prodMk contDiffOn_id) (fun _ _=>mem_univ _)
  have invSym (y : SpaceTimeModel) (Y : y∈U) : ((G y)⁻¹).transpose=(G y)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,gSym y Y]
  have unit (y : SpaceTimeModel) (Y : y∈U) : chartB G y (N y) (N y)= -1 :=
    actualGraph_written_same_physical_normal_is_unit G p y (gSym y Y) (isUnit_iff_ne_zero.mpr (gDet y Y).ne)
      (invSym y Y) (press y Y)
  have orth (x : SpaceModel) (X : x∈O) :
      ∀ v,chartB G (j x) (N (j x)) (fderiv ℝ j x v)=0 :=
    (actualGraph_same_tilted_vertical_pressure_pays_the_unit_normal_and_orthogonality_of_the_true_height
      G u x ((uS.contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)) (gSym _ (surf X))
      (isUnit_iff_ne_zero.mpr (gDet _ (surf X)).ne) (invSym _ (surf X)) (press _ (surf X))).2
  refine ⟨NS,?_⟩
  intro x X
  have zU := surf X
  have uc := uS.contDiffAt (Oo.mem_nhds X)
  have u₁ : DifferentiableAt ℝ u x := uc.differentiableAt (by simp)
  have u₂ : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (dU.contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)
  have pos (v : SpaceModel) (nv : v≠0) :
      0<endMatrixPair (actualGraphImmersionNativeH G j x) v v :=
    actualGraph_the_original_written_chart_cone_pays_strict_positivity_of_the_same_tilted_graph_tangents
      G U V C u x u₁ zU (N (j x)) (unit _ zU) (orth x X) v nv
  obtain ⟨P,XP,PS,_⟩ := actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
    G U Uo gS gDet u x zU (press _ zU)
  have flux (i : Ix3) : DifferentiableAt ℝ (F i) (actualGraphFullJetDisplay u x) :=
    ((PS i.succ).contDiffAt (P.isOpen.mem_nhds XP)).differentiableAt (by simp)
  refine ⟨unit _ zU,orth x X,pos,?_⟩
  have zN := Uo.mem_nhds zU
  have jet : MetricJetAt G (j x) := fun i j=>((gS i j).contDiffAt zN).differentiableAt (by simp)
  have inv : MetricJetAt (fun y=>(G y)⁻¹) (j x) :=
    fun i j=>((invS i j).contDiffAt zN).differentiableAt (by simp)
  have ND : DifferentiableAt ℝ N (j x) := (NS.contDiffAt zN).differentiableAt (by simp)
  have J : ContDiffAt ℝ (1+1) j x := (jS.contDiffAt (Oo.mem_nhds X)).of_le (by simp)
  have geom := actualGraph_the_true_ambient_unit_extension_normal_divergence_is_the_own_native_immersion_maximal_gauge
    G j N x (conn _ zU) J ND ((Uo.eventually_mem zU).mono unit)
      ((Oo.eventually_mem X).mono orth) (actualGraph_a_true_strict_positive_spatial_quadratic_form_has_its_own_nonsingular_matrix _ pos)
  have div := actualGraph_the_same_tilted_classical_jet_residual_reads_zero_original_ambient_normal_divergence
    G u x u₁ u₂ jet (gSym _ zU) (gDet _ zU) inv
    (fun i=>((pS i).contDiffAt zN).differentiableAt (by simp)) (press _ zU) flux (Law x X)
  exact geom.symm.trans div

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_a_true_strict_positive_spatial_quadratic_form_has_its_own_nonsingular_matrix
#print axioms EMClassification.Tod4.actualGraph_the_real_tilted_limit_of_the_original_nonstationary_law_gets_maximal_gauge_from_its_own_cone_and_full_jet_room
