import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SHIFTED_FOUR_CARTESIAN_CHART_R3
import TOD2_REALIZATION_ACTUAL_CARTESIAN_POLAR_FIRST_COLUMNS_EXACT_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_BL_SHIFTED_CARTESIAN_BILINEAR_R3
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7

/-! Every true Cartesian tangent vector is sent to the five exact
native BL derivatives, including the complete angular sphere. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
local notation "E" => SpaceTimeModel

theorem kn_actual_same_Cartesian_inverse_five_true_BL_tangent_slots (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let f:=(knActualCartesianWrite P).symm
    ∀(z:knActualShiftedFourCartesianOpen P) (u:E),
      let x:=knActualCartesianSpatialCL z.val
      let v:=knActualCartesianSpatialCL u
      let q:=‖x‖⁻¹
      let n:=originalActualEuclideanDirection x
      knActualNativeBLVelocity P (f z) (mfderiv STModel STModel f z u)=
        knActualShiftedCartesianBLSlots q (WithLp.ofLp n) (axisRead 0 u) (WithLp.ofLp v) := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ (KNExteriorCarrier P):=kn_actual_original_exterior_has_published_four_axis_manifold P
  let f:=(knActualCartesianWrite P).symm
  let D:=knActualShiftedFourCartesianOpen P
  change ∀(z:D) (u:E),_
  intro z u x v q n
  let L:=knActualCartesianSpatialCL
  have Z : x≠0:=norm_pos_iff.mp
    ((sub_nonneg.mpr (kn_original_root_exact_and_nonnegative P (outer P)).2.2).trans_lt z.property)
  have R := original_actual_euclidean_radius_and_unit_direction_true_Frechet_prices x v Z
  have S : MDifferentiableAt STModel STModel f z:=
    (kn_actual_entire_Cartesian_write_and_inverse_are_smooth P).2.contMDiffAt.mdifferentiableAt (by simp)
  let a:=knExteriorGenuineObservations P
  let e:=mfderiv STModel STModel f z u
  let w:=knActualShiftedCartesianBLSlots q (WithLp.ofLp n) (axisRead 0 u) (WithLp.ofLp v)
  have eq (i:Fin 5) (b:E→ℝ) (B:DifferentiableAt ℝ b z.val) (H:a i∘f=b∘(Subtype.val:D→E)) :
      mfderiv STModel RModel (a i) (f z) e=fderiv ℝ b z.val u := by
    have A : MDifferentiableAt STModel RModel (a i) (f z):=
      (kn_actual_native_observations_smooth_in_published_atlas P i).contMDiffAt.mdifferentiableAt (by simp)
    have d : MDifferentiableAt STModel STModel (Subtype.val:D→E) z:=
      (contMDiff_subtype_val (I:=STModel) (U:=D) (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
    have b' : MDifferentiableAt STModel RModel b z.val:=mdifferentiableAt_iff_differentiableAt.mpr B
    have U : (mfderiv STModel STModel (Subtype.val:D→E) z u:E)=u:=
      actual_euclidean_open_subtype_inclusion_derivative_is_true_identity D z u
    have F₁ : (mfderiv STModel RModel (a i∘f) z u:ℝ)=mfderiv STModel RModel (a i) (f z) e:=
      mfderiv_comp_apply z A S u
    have F₂ : (mfderiv STModel RModel (b∘(Subtype.val:D→E)) z u:ℝ)=
        mfderiv STModel RModel b z.val u:=
      (mfderiv_comp_apply z b' d u).trans
        (congrArg (fun y:E=>mfderiv STModel RModel b z.val y) U)
    exact F₁.symm.trans ((congrArg (fun b:D→ℝ=>mfderiv STModel RModel b z u) H).trans
      (F₂.trans (congrArg (fun K:E→L[ℝ]ℝ=>K u) mfderiv_eq_fderiv)))
  have B₀ : mfderiv STModel RModel (a 0) (f z) e=w.1.1:=
    (eq 0 (axisRead 0) (axisRead 0).differentiableAt (funext fun y=>(kn_actual_Cartesian_write_reads_time_radius_sphere P y).1)).trans
      (congrArg (fun K:E→L[ℝ]ℝ=>K u) (axisRead 0).fderiv)
  have dn : DifferentiableAt ℝ originalActualEuclideanDirection x:=
    ((actual_euclidean_unit_direction_smooth_on_punctured_space.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds Z))).differentiableAt (by simp)
  have dr : DifferentiableAt ℝ (fun y:SpaceModel=>‖y‖) x:=
    (contDiffAt_norm ℝ Z : ContDiffAt ℝ 1 _ x).differentiableAt (by simp)
  have B₁ : mfderiv STModel RModel (a 1) (f z) e=w.1.2:=by
    refine (eq 1 (fun y=>‖L y‖+P.M) ((dr.comp z.val L.differentiableAt).add_const _)
      (funext fun y=>(kn_actual_Cartesian_write_reads_time_radius_sphere P y).2.1)).trans ?_
    have hd := (dr.hasFDerivAt.comp z.val L.hasFDerivAt).add_const P.M
    exact (congrArg (fun K:E→L[ℝ]ℝ=>K u) hd.fderiv).trans R.1
  have B₂ (i:Ix3) : mfderiv STModel RModel (a i.succ.succ) (f z) e=w.2 i:=by
    let K:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj i
    have h : a i.succ.succ∘f=(fun y:D=>K (originalActualEuclideanDirection (L y.val))):=by
      funext y
      exact congrFun ((kn_actual_Cartesian_write_reads_time_radius_sphere P y).2.2) i
    have C₁ : DifferentiableAt ℝ (originalActualEuclideanDirection ∘ (L:E→SpaceModel)) z.val:=
      DifferentiableAt.comp z.val dn L.differentiableAt
    have C₂ : DifferentiableAt ℝ (fun y:E=>K (originalActualEuclideanDirection (L y))) z.val:=
      DifferentiableAt.comp z.val K.differentiableAt C₁
    refine (eq _ (fun y:E=>K (originalActualEuclideanDirection (L y))) C₂ h).trans ?_
    have hd := K.hasFDerivAt.comp z.val (dn.hasFDerivAt.comp z.val L.hasFDerivAt)
    refine (congrArg (fun K:E→L[ℝ]ℝ=>K u) hd.fderiv).trans ?_
    change K (fderiv ℝ originalActualEuclideanDirection x v)=w.2 i
    rw [R.2]
    rfl
  apply Prod.ext
  · exact Prod.ext B₀ B₁
  · exact funext B₂

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_Cartesian_inverse_five_true_BL_tangent_slots
