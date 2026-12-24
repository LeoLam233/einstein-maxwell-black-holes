import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_EXACT_CARTESIAN_GRAPH_R2
import TOD2_REALIZATION_KN_ACTUAL_SPHERE_SMOOTH_FROM_THREE_PHYSICAL_ROWS_R4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_OBSERVABLES
import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_INVERSE_RADIUS_WEIGHTED_ALL_JETS_R4
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! The genuine cut graph in the old shifted Cartesian marking is
smooth and immersed. Its global smooth projection reads all three
original Cartesian variables even on the rotation axes. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_shifted_cartesian_polar_projection_is_smooth
    (P:Parameters) :
    let U:=knExteriorOpenRadial P
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let D:=knActualShiftedCartesianOpen P
    ContMDiff STModel CutModel ∞ (fun x:KNTrueOpenProduct U=>(knActualShiftedCartesianRadialSphereHomeomorph P x.2:D)) := by
  intro U
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let D:=knActualShiftedCartesianOpen P
  let q:=fun x:KNTrueOpenProduct U=>knActualShiftedCartesianRadialSphereHomeomorph P x.2
  change ContMDiff STModel CutModel ∞ q
  apply (ContMDiff.subtypeVal_comp_iff D q).mp
  have C (i:Fin 3) : ContMDiff STModel RModel ∞ (fun x:KNTrueOpenProduct U=>x.2.2.val i):=
    kn_actual_open_product_observations_smooth_in_same_atlas U i.succ.succ
  have r : ContMDiff STModel RModel ∞ (fun x:KNTrueOpenProduct U=>x.2.1.val-P.M):=
    (kn_actual_open_product_observations_smooth_in_same_atlas U 1).sub contMDiff_const
  let L : Spatial≃L[ℝ]SpaceModel:=(WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv
  have n : ContMDiff STModel (modelWithCornersSelf ℝ Spatial) ∞ (fun x:KNTrueOpenProduct U=>x.2.2.val):=
    contMDiff_pi_space.mpr C
  exact r.smul (L.contDiff.contMDiff.comp n)

theorem kn_actual_native_cut_same_cartesian_graph_has_smooth_tangent
    (P:Parameters) (ρ τ:ℝ) (hρ:0<ρ) :
    let X:=KNExteriorCarrier P
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let D:=knActualShiftedCartesianOpen P
    let j:=knActualOriginalCutGraph P ρ τ hρ
    ContMDiff CutModel STModel ∞ j∧∀x:D,Injective (mfderiv CutModel STModel j x) := by
  intro X
  let U:=knExteriorOpenRadial P
  let _ : ChartedSpace ℝ (Ioi (outer P)):=TopologicalSpace.Opens.instChartedSpace U
  let _ : IsManifold RModel ∞ (Ioi (outer P)):=inferInstanceAs (IsManifold RModel ∞ U)
  let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
  let _ : IsManifold KNActualSphereModel ∞ KNUnitDirection:=knOriginalUnitSphereIsManifold
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ X:=kn_actual_exterior_carrier_manifold P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  let D:=knActualShiftedCartesianOpen P
  let A:=knActualShiftedCartesianRadialSphereHomeomorph P
  let j:=knActualOriginalCutGraph P ρ τ hρ
  let W:=knActualOriginalCutRadial P ρ hρ
  let r:=fun x:D=>(A.symm x).1
  let n:=fun x:D=>(A.symm x).2
  change ContMDiff CutModel STModel ∞ j∧∀x:D,Injective (mfderiv CutModel STModel j x)
  have X0 (x:D):x.val≠0:=by
    have M : P.M≤outer P:=(kn_original_root_exact_and_nonnegative P (outer P)).2.2
    have N : 0<‖x.val‖:=(sub_nonneg.mpr M).trans_lt x.property
    exact norm_pos_iff.mp N
  have p : ContMDiff CutModel CutModel ∞ (Subtype.val:D→SpaceModel):=
    contMDiff_subtype_val (I:=CutModel) (U:=D)
  have C : ContMDiff CutModel RModel ∞ (fun x:D=>‖x.val‖):=by
    intro x
    exact ((contDiffAt_norm ℝ (X0 x)).contMDiffAt).comp x p.contMDiffAt
  have rs : ContMDiff CutModel RModel ∞ (fun x:D=>(r x).val):=C.add contMDiff_const
  have R : ContMDiff CutModel RModel ∞ r:=(ContMDiff.subtypeVal_comp_iff U r).mp rs
  have nn : ContMDiff CutModel CutModel ∞ (fun x:D=>‖x.val‖⁻¹ • x.val):=
    (C.inv₀ (fun x=>(norm_pos_iff.mpr (X0 x)).ne')).smul p
  have NS : ContMDiff CutModel KNActualSphereModel ∞ n:=by
    apply kn_actual_sphere_smooth_from_same_three_cartesian_rows CutModel n
      (continuous_snd.comp A.symm.continuous)
    intro i
    let L : SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj i
    exact L.contDiff.contMDiff.comp nn
  have t : ContMDiff CutModel RModel ∞ (fun x:D=>τ-W (r x).val):=by
    apply contMDiff_const.sub
    intro x
    have H := (kn_actual_original_cut_radial_all_time_reads P ρ hρ).1
    have X := H.contDiffAt (isOpen_Ioi.mem_nhds ((r x).property))
    exact X.contMDiffAt.comp x rs.contMDiffAt
  let _ : ChartedSpace (ModelProd ℝ (ℝ×ℝ)) (Ioi (outer P)×KNUnitDirection):=
    prodChartedSpace ℝ (Ioi (outer P)) (ℝ×ℝ) KNUnitDirection
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  have jt : ContMDiff CutModel I ∞ j := by
    rw [show I=RModel.prod (RModel.prod KNActualSphereModel) from by
      simp only [I,KNActualSphereModel,modelWithCornersSelf_prod]]
    exact t.prodMk (R.prodMk NS)
  have jS : ContMDiff CutModel STModel ∞ j:=
    (actualLinearReceiving_same_point_smooth_both_ways knProductToPublishedModel).1.comp jt
  refine ⟨jS,?_⟩
  let q:=fun x:X=>A x.2
  have S : ContMDiff STModel CutModel ∞ q:=kn_actual_native_shifted_cartesian_polar_projection_is_smooth P
  have Q : q∘j=(id:D→D):=funext (fun x=>A.apply_symm_apply x)
  intro x u v H
  have D₀ (w:TangentSpace CutModel x) :=
    mfderiv_comp_apply x (S.contMDiffAt.mdifferentiableAt (by simp))
      (jS.contMDiffAt.mdifferentiableAt (by simp)) w
  rw [Q,mfderiv_id] at D₀
  exact (D₀ u).trans ((congrArg (fun a:E=>mfderiv STModel CutModel q (j x) a) H).trans (D₀ v).symm)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_shifted_cartesian_polar_projection_is_smooth
#print axioms EMClassification.KNConverse.kn_actual_native_cut_same_cartesian_graph_has_smooth_tangent
