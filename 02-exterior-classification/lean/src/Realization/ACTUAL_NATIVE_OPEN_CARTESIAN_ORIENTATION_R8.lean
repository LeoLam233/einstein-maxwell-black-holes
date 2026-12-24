import TOD4_ACTUAL_ORIENTATION_JACOBIAN_R3
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import MODEL_FOUNDATION_R3
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2

/-! The original open exterior's native Cartesian coordinates fix
one and the same ambient orientation in every actual chart. The
choice is independent of the electromagnetic field and its zeros. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology TopologicalSpace Tod4
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

def originalActualNativeWrittenJac (q:M→E) (p:M) (x:E) : E→L[ℝ]E :=
  fderiv ℝ (q∘(extChartAt STModel p).symm) x

theorem original_actualNativeWrittenJac_exact_manifold_columns
    (D:Set M) (Do:IsOpen D) (q:M→E) (Q:ContMDiffOn STModel STModel ∞ q D)
    (p:M) (x:E) (X:x∈(extChartAt STModel p).target)
    (Y:(extChartAt STModel p).symm x∈D) :
    let z:=(extChartAt STModel p).symm x
    (originalActualNativeWrittenJac q p x)=
      (mfderiv STModel STModel q z).comp (mfderiv STModel STModel (extChartAt STModel p).symm x) := by
  intro z
  have a:MDifferentiableAt STModel STModel (extChartAt STModel p).symm x:=
    ((contMDiffOn_extChartAt_symm (n:=∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds X)).mdifferentiableAt (by simp)
  have b:MDifferentiableAt STModel STModel q z:=(Q.contMDiffAt (Do.mem_nhds Y)).mdifferentiableAt (by simp)
  change (fderiv ℝ (q∘(extChartAt STModel p).symm) x)=_
  rw [←mfderiv_eq_fderiv]
  exact mfderiv_comp x b a

theorem original_actual_sign_of_product_frame_is_compatible
    (a b t:ℝ) (A:a≠0) (B:b≠0) (T:a=b*t) :
    0<(if 0<a then (1:ℝ) else -1)*(if 0<b then 1 else -1)*t := by
  by_cases ha:0<a <;> by_cases hb:0<b
  · simp only [ite_eq_left ha,ite_eq_left hb,one_mul]
    by_contra! N
    have L:=mul_nonpos_of_nonneg_of_nonpos hb.le N
    linarith only [L,T,ha]
  · have hb₀ : b<0:=lt_of_le_of_ne (le_of_not_gt hb) B
    simp only [ite_eq_left ha,ite_eq_right hb,one_mul,neg_one_mul]
    apply neg_pos.mpr
    by_contra! N
    have L:=mul_nonpos_of_nonpos_of_nonneg hb₀.le N
    linarith only [L,T,ha]
  · have ha₀ : a<0:=lt_of_le_of_ne (le_of_not_gt ha) A
    simp only [ite_eq_right ha,ite_eq_left hb,mul_one,neg_one_mul]
    apply neg_pos.mpr
    by_contra! N
    have L:=mul_nonneg hb.le N
    linarith only [L,T,ha₀]
  · have ha₀ : a<0:=lt_of_le_of_ne (le_of_not_gt ha) A
    have hb₀ : b<0:=lt_of_le_of_ne (le_of_not_gt hb) B
    simp only [ite_eq_right ha,ite_eq_right hb,neg_mul,one_mul,mul_neg,neg_neg]
    by_contra! N
    have L:=mul_nonneg_of_nonpos_of_nonpos hb₀.le N
    linarith only [L,T,ha₀]

theorem original_actual_cartesian_developing_chart_produces_one_ambient_orientation
    (D:Set M) (Do:IsOpen D) (q:M→E) (Q:ContMDiffOn STModel STModel ∞ q D)
    (inv:∀y∈D,Bijective (mfderiv STModel STModel q y)) :
    ∃o:ActualOrientationOn D,∀p x,
      o.sign p x=(if 0<(writtenCoordMatrix (originalActualNativeWrittenJac q p x)).det then 1 else -1) := by
  let d:=fun p x=>(writtenCoordMatrix (originalActualNativeWrittenJac q p x)).det
  let o:=fun p x=>if 0<d p x then (1:ℝ) else -1
  let e (p:M) := extChartAt STModel p
  have D₀ (p:M) (x:E) (X:x∈(e p).target) (Y:(e p).symm x∈D):d p x≠0:=by
    let z:=(e p).symm x
    let A:=mfderiv STModel STModel q z
    let B:=mfderiv STModel STModel (e p).symm x
    have Af:Bijective A:=inv z Y
    have Bf:Bijective B:=actualWrittenInverseDerivative_bijective p x X
    let J:E≃L[ℝ]E:=(LinearEquiv.ofBijective (A.comp B).toLinearMap (Af.comp Bf)).toContinuousLinearEquiv
    have R : d p x=(writtenCoordMatrix J.toContinuousLinearMap).det := by
      unfold d
      rw [original_actualNativeWrittenJac_exact_manifold_columns D Do q Q p x X Y]
      rfl
    have P : (writtenCoordMatrix J.toContinuousLinearMap)*(writtenCoordMatrix J.symm.toContinuousLinearMap)=1:=by
      rw [←writtenCoordMatrix_mul,show J.toContinuousLinearMap.comp J.symm.toContinuousLinearMap=
        ContinuousLinearMap.id ℝ E by ext u : 1; exact J.apply_symm_apply u,writtenCoordMatrix_id]
    rw [R]
    intro t
    have s:=congrArg Matrix.det P
    rw [Matrix.det_mul,t,zero_mul,Matrix.det_one] at s
    exact zero_ne_one s
  have Dcomp (p r y:M) (Y:y∈D) (Hp:y∈(e p).source) (Hr:y∈(e r).source) :
      d p (e p y)=d r (e r y)*orientationTransitionDet p r y:=by
    have L₀:=original_actualNativeWrittenJac_exact_manifold_columns D Do q Q p (e p y)
      ((e p).map_source Hp) (by rwa [(e p).left_inv Hp])
    have L₁:=original_actualNativeWrittenJac_exact_manifold_columns D Do q Q r (e r y)
      ((e r).map_source Hr) (by rwa [(e r).left_inv Hr])
    have S : (originalActualNativeWrittenJac q p (e p y))=
        (originalActualNativeWrittenJac q r (e r y)).comp (actualTransitionJacobian p r y) := by
      rw [L₀,L₁,(e p).left_inv Hp,(e r).left_inv Hr]
      ext u : 1
      have A:=actualTransitionJacobian_eval Hp Hr u
      have T:=chartBackward_forward r y Hr ((mfderiv STModel STModel (e p).symm (e p y)) u)
      exact congrArg ((mfderiv STModel STModel q y):E→L[ℝ]E)
        ((congrArg (chartBackward r y) A).trans T).symm
    unfold d
    change (writtenCoordMatrix (originalActualNativeWrittenJac q p (e p y))).det=_
    rw [S,writtenCoordMatrix_mul,Matrix.det_mul]
    rfl
  refine ⟨{sign:=o,continuous:=?_,sign_unit:=?_,transitions:=?_},fun _ _=>rfl⟩
  · intro p z Z
    let W:=(e p).target∩(e p).symm ⁻¹' D
    have op:IsOpen W:=
      ((continuousOn_extChartAt_symm (I:=STModel) p).isOpen_inter_preimage
        (isOpen_extChartAt_target p) Do)
    have c : ContDiffOn ℝ ∞ (q∘(e p).symm) W:=
      contMDiffOn_iff_contDiffOn.mp (Q.comp
        ((contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).mono inter_subset_left)
        (fun _ X=>X.2))
    change ContinuousWithinAt (o p) W z
    have DJ : ContinuousAt (d p) z:=by
      have D₁ : ContinuousAt (fderiv ℝ (q∘(e p).symm)) z:=
        ((c.contDiffAt (op.mem_nhds Z)).fderiv_right (m:=1) (by simp)).continuousAt
      have D₂ (i j:Ix4):ContinuousAt (fun x=>originalActualNativeWrittenJac q p x (eAxis j) i) z:=
        (axisRead i).continuous.continuousAt.comp (D₁.clm_apply continuousAt_const)
      have J : ContinuousAt (fun y:E=>writtenCoordMatrix (originalActualNativeWrittenJac q p y)) z:=by
        change ContinuousAt (fun y:E=>fun i:Ix4=>fun j:Ix4=>originalActualNativeWrittenJac q p y (eAxis j) i) z
        exact continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>D₂ i j))
      exact (continuous_id.matrix_det.continuousAt.comp J)
    have h:=D₀ p z Z.1 Z.2
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne h with H|H
    · have A : ContinuousAt (fun _ : E=>(-1:ℝ)) z:=continuousAt_const
      refine A.congr_of_eventuallyEq ?_
      filter_upwards [DJ.eventually (Iio_mem_nhds H)] with x X
      have x₀:d p x<0:=X
      simp only [o,ite_eq_right x₀.not_gt]
    · have A : ContinuousAt (fun _ : E=>(1:ℝ)) z:=continuousAt_const
      refine A.congr_of_eventuallyEq ?_
      filter_upwards [DJ.eventually (Ioi_mem_nhds H)] with x X
      have x₀:0<d p x:=X
      simp only [o,ite_eq_left x₀]
  · intro p x _ _
    by_cases h:0<d p x
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  · intro p r y Y Hp Hr
    exact original_actual_sign_of_product_frame_is_compatible _ _ _
      (D₀ p (e p y) ((e p).map_source Hp) (by rwa [(e p).left_inv Hp]))
      (D₀ r (e r y) ((e r).map_source Hr) (by rwa [(e r).left_inv Hr]))
      (Dcomp p r y Y Hp Hr)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actualNativeWrittenJac_exact_manifold_columns
#print axioms EMClassification.ConverseGlue.original_actual_sign_of_product_frame_is_compatible
#print axioms EMClassification.ConverseGlue.original_actual_cartesian_developing_chart_produces_one_ambient_orientation
