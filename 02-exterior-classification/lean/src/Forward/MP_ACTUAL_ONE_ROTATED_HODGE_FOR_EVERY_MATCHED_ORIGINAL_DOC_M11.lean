import TOD2_FORWARD_MP_ACTUAL_PUBLIC_MATCH_DETERMINES_ROTATED_NATIVE_PAIRS_M10
import TOD2_FORWARD_ACTUAL_OPEN_CHART_BOTH_DERIVATIVES_ARE_MUTUAL_INVERSES_M1
import TOD2_REALIZATION_MP_ACTUAL_ONE_NATIVE_CARTESIAN_DUAL_ON_SAME_DOC_R4

/-! Forward, for an arbitrary original spacetime. Its actual matching
chart chooses one orientation on all of the exterior. Its inverse
pulls the unchanged physical H.F and its Hodge to the two rotated
native model tensors with reciprocal signs. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology Tod4 ConverseGlue
open scoped BigOperators Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_forward_one_original_Hodge_and_both_inverse_pulls
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (a θ:ℝ)
    (c:ChartDiffeo H.outside (MPregion P)) (matchMP:MatchesMPInAt H P a θ c) :
    ∃ B:MetricField M, ActualDualOn H.outside H.g H.F B ∧
      ∀z∈MPregion P,∀u v:E,
      let j:E→L[ℝ]E:=mfderiv STModel STModel c.invFun z
      H.F (c.invFun z) (j u) (j v)=chartB (P.actualMPMarkedPencil (Real.cos θ) (Real.sin θ)) z u v∧
      B (c.invFun z) (j u) (j v)=chartB (P.actualMPMarkedPencil (-Real.sin θ) (Real.cos θ)) z u v := by
  let G:=P.actualMPFullNativeMetric
  let A:=P.actualMPMarkedPencil (Real.cos θ) (Real.sin θ)
  let Q:=P.actualMPMarkedPencil (-Real.sin θ) (Real.cos θ)
  let B:=originalNativeCartesianAmbientDual c.toFun G A
  have O:IsOpen (MPregion P):=by rw [mp_actual_published_region_is_same_native_Cartesian_exterior P];exact P.actualMPExteriorOpen.isOpen
  have d:=H.actualOutside_isOpen
  have den (x:M) (_X:x∈H.outside):(G (c.toFun x)).det<0:=by
    let U:=P.actualMPFullNativeH (c.toFun x)
    have pos:0<U:=P.actualMPAmbientH_pos _
    have t:(mpStaticNativeMetric U).det= -(U^2)^2:=by
      simp [mpStaticNativeMetric,Matrix.det_diagonal,Fin.prod_univ_succ]
      field_simp [pos.ne']
    change (mpStaticNativeMetric U).det<0
    rw [t]
    exact neg_lt_zero.mpr (sq_pos_of_pos (sq_pos_of_pos pos))
  have G₀ (x:M) (X:x∈H.outside) (u v:TVec x) :
      let J:E→L[ℝ]E:=mfderiv STModel STModel c.toFun x
      H.g x u v=chartB G (c.toFun x) (J u) (J v) := by
    intro J
    exact ((matchMP.2 x X).2.1 u v).trans
      ((P.mp_actual_marked_public_model_on_same_original_region (c.mapsTo X) (J u) (J v) (Real.cos θ) (Real.sin θ)).1)
  have F₀ (x:M) (X:x∈H.outside) (u v:TVec x) :
      let J:E→L[ℝ]E:=mfderiv STModel STModel c.toFun x
      H.F x u v=chartB A (c.toFun x) (J u) (J v) := by
    intro J
    exact ((matchMP.2 x X).2.2 u v).trans
      ((P.mp_actual_marked_public_model_on_same_original_region (c.mapsTo X) (J u) (J v) (Real.cos θ) (Real.sin θ)).2)
  refine ⟨B,original_same_native_cartesian_pullback_recognizes_true_ambient_dual H.outside d c.toFun c.smooth
    (fun x X=>(actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside (MPregion P) d O c x X).2.2)
    H.g H.F H.lorentz G A den G₀ F₀,?_⟩
  intro z Z u v j
  have Y:=c.mapsInv Z
  let k:E→L[ℝ]E:=mfderiv STModel STModel c.toFun (c.invFun z)
  have reciprocal (w:E):k (j w)=w:=by
    have f:MDifferentiableAt STModel STModel c.invFun z:=(c.inv_smooth.contMDiffAt (O.mem_nhds Z)).mdifferentiableAt (by simp)
    have g:MDifferentiableAt STModel STModel c.toFun (c.invFun z):=(c.smooth.contMDiffAt (d.mem_nhds Y)).mdifferentiableAt (by simp)
    have eq:c.toFun∘c.invFun=ᶠ[𝓝 z] id:=(O.eventually_mem Z).mono fun _ z=>c.right_inv z
    have D:mfderiv STModel STModel (c.toFun∘c.invFun) z=ContinuousLinearMap.id ℝ E:=
      (eq.mfderiv_eq (I:=STModel) (I':=STModel)).trans (mfderiv_id (I:=STModel) (x:=z))
    exact (mfderiv_comp_apply z g f w).symm.trans (congrArg (fun h:E→L[ℝ]E=>h w) D)
  have pull (W:Cov2):chartB W (c.toFun (c.invFun z)) (k (j u)) (k (j v))=chartB W z u v:=by
    rw [reciprocal,reciprocal,c.right_inv Z]
  refine ⟨(F₀ _ Y _ _).trans (pull A),?_⟩
  let R:Cov2:=fun w=>physicalPointDual (G w) (A w) 1
  have eq:R z=Q z:=P.mp_actual_same_native_positive_Hodge_rotates_the_dyonic_model z _ _
  exact (original_native_cartesian_ambient_dual_pair c.toFun G A _ _ _).trans ((pull R).trans
    (congrArg (fun q:FourMatrix=>chartB (fun _=>q) z u v) eq))

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_forward_one_original_Hodge_and_both_inverse_pulls
