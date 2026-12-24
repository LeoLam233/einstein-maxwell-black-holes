import TOD2_REALIZATION_MP_ACTUAL_COMPACT_NATIVE_DIAMOND_R10
import TOD2_REALIZATION_ACTUAL_GLOBAL_HYPERBOLICITY_FROM_PHYSICAL_SLABS_R9

/-! Actual global hyperbolicity of the true MP exterior for every
finite distinct positive centre family, on the same manifold and
with the same native Einstein-Maxwell field. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace Metric ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def actualMPNativeAxisClockCost : ℝ := ∑i:Ix4,‖eAxis i‖

theorem actual_mp_axis_cost_nonneg : 0≤actualMPNativeAxisClockCost :=
  Finset.sum_nonneg (fun _ _=>norm_nonneg _)

theorem actual_mp_cartesian_ambient_distance_controlled_by_same_native_slots (x y:E) :
    dist x y≤‖fun i:Ix4=>actualMPNativeAxisClockCost*(axisRead i y-axisRead i x)‖ := by
  let K:=actualMPNativeAxisClockCost
  let w:=fun i:Ix4=>axisRead i y-axisRead i x
  have wN (i:Ix4) : |w i|≤‖w‖ := by
    simpa only [Real.norm_eq_abs] using
      ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).1 (le_refl ‖w‖) i)
  have h : dist x y≤K*‖w‖ := calc
    _=‖y-x‖ := by rw [dist_comm,dist_eq_norm]
    _=‖∑i:Ix4,w i • eAxis i‖ := by
      exact congrArg norm (sum_smul_eAxis (y-x)).symm
    _≤∑i:Ix4,‖w i • eAxis i‖:=norm_sum_le _ _
    _≤∑i:Ix4,‖w‖*‖eAxis i‖:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (wN i) (norm_nonneg _)
    _=_ := by rw [←Finset.mul_sum,mul_comm];rfl
  have hE : (fun i:Ix4=>K*(axisRead i y-axisRead i x))=K • w := by
    funext i
    rfl
  rw [hE,norm_smul,Real.norm_eq_abs,abs_of_nonneg actual_mp_axis_cost_nonneg]
  exact h

theorem actual_mp_manifold_has_physical_clock_geometry (P:MPCenters k)
    (D:Set P.actualMPExteriorOpen) :
    let T:=fun x:D=>axisRead 0 x.val.val
    ActualPhysicalClockGeometry P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver
      D T actualMPNativeAxisClockCost := by
  intro T
  let K:=actualMPNativeAxisClockCost
  let J:=fun (i:Ix4) (x:P.actualMPExteriorOpen)=>K*axisRead i x.val
  let τ:=fun x:P.actualMPExteriorOpen=>axisRead 0 x.val
  have C (i:Ix4) : Continuous (fun x:P.actualMPExteriorOpen=>axisRead i x.val) :=
    (axisRead i).continuous.comp continuous_subtype_val
  have D₀ (x:P.actualMPExteriorOpen) (i:Ix4) :
      MDifferentiableAt STModel RModel (fun x:P.actualMPExteriorOpen=>axisRead i x.val) x :=
    (mdifferentiableAt_iff_differentiableAt.mpr (axisRead i).differentiableAt).comp x
      ((contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=P.actualMPExteriorOpen)).contMDiffAt.mdifferentiableAt (by simp))
  have JD (i:Ix4) (p:P.actualMPExteriorOpen) : MDifferentiableAt STModel RModel (J i) p := by
    exact (show ContMDiff RModel RModel ∞ (fun s:ℝ=>K*s) from
      contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)).contMDiffAt.mdifferentiableAt (by simp) |>.comp p (D₀ p i)
  apply actual_physical_clock_geometry_from_same_manifold_observables
    P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver D τ J K
    (C 0) (fun i=>continuous_const.mul (C i)) (fun x _=>D₀ x 0) (fun i x _=>JD i x)
    ?_ ?_ actual_mp_axis_cost_nonneg
  · intro x y
    have H := actual_mp_cartesian_ambient_distance_controlled_by_same_native_slots x.val.val y.val.val
    change dist x.val.val y.val.val≤‖fun i=>J i y.val-J i x.val‖
    simpa only [J,mul_sub] using H
  · intro x _ u Fut
    have p := P.actual_mp_manifold_causal_velocity_prices x u Fut
    have R : actualManifoldClockScalarDifferential τ x u=axisRead 0 u :=
      actual_euclidean_open_subtype_scalar_axes_have_literal_directional_rows P.actualMPExteriorOpen x u 0
    rw [R]
    refine ⟨p.1,fun i=>?_⟩
    have A : |axisRead i u|≤axisRead 0 u := by
      refine Fin.cases ?_ (fun j=>?_) i
      · rw [abs_of_pos p.1]
      · exact ((pi_norm_le_iff_of_nonneg p.1.le).1 p.2.1) j
    have DJ : actualManifoldClockScalarDifferential (J i) x u=K*axisRead i u := by
      let L:ℝ→L[ℝ]ℝ:=K • ContinuousLinearMap.id ℝ ℝ
      have C₀ : MDifferentiableAt RModel RModel L (axisRead i x.val) :=
        mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt
      have H : (show ℝ from mfderiv STModel RModel ((L:ℝ→ℝ)∘(fun x:P.actualMPExteriorOpen=>axisRead i x.val)) x u)=
          (show ℝ from mfderiv RModel RModel L (axisRead i x.val)
            (mfderiv STModel RModel (fun x:P.actualMPExteriorOpen=>axisRead i x.val) x u)) :=
        mfderiv_comp_apply x C₀ (D₀ x i) u
      have J₀ : (show ℝ→L[ℝ]ℝ from mfderiv RModel RModel L (axisRead i x.val))=L := by
        rw [mfderiv_eq_fderiv,L.fderiv]
      have J₁ : (show ℝ from mfderiv STModel RModel (fun x:P.actualMPExteriorOpen=>axisRead i x.val) x u)=axisRead i u :=
        actual_euclidean_open_subtype_scalar_axes_have_literal_directional_rows P.actualMPExteriorOpen x u i
      exact H.trans (congrArg₂ (fun (D:ℝ→L[ℝ]ℝ) (v:ℝ)=>D v) J₀ J₁)
    rw [DJ,abs_mul,abs_of_nonneg actual_mp_axis_cost_nonneg]
    exact mul_le_mul_of_nonneg_left A actual_mp_axis_cost_nonneg

theorem actual_mp_original_punctured_native_exterior_globally_hyperbolic (P:MPCenters k) :
    let g:=P.actualMPManifoldExteriorMetric
    let F:=P.actualMPManifoldExteriorFaraday
    let N:=P.actualMPManifoldExteriorObserver
    SmoothTwoTensor g∧SmoothTwoTensor F∧PhysicalEquations g F∧LorentzSignature g∧
    ContinuousDirection N∧(∀x,g x (N x) (N x)<0)∧GlobalHyperbolicityOn g N univ := by
  intro g F N
  have ⟨GS,FS⟩:=P.actual_mp_manifold_ext_smooth_true_fields
  have ⟨hLor,Gc⟩:=P.actual_mp_manifold_ext_same_observer_signature_and_contraction
  have V:=P.actual_mp_manifold_ext_observer_continuous
  have H (x:P.actualMPExteriorOpen) : g x (N x) (N x)<0 := by
    have G:=Gc x (N x)
    rw [show axisRead 0 (N x)=1 by simp [N,actualMPManifoldExteriorObserver,axisRead,eAxis],mul_one] at G
    rw [G]
    have p := norm_mp_actual_harmonic_margin P ⟨normMPNativeSpatialProjection x.val,
      P.actual_mp_exterior_in_original_spatial_model x⟩
    exact neg_lt_zero.mpr (inv_pos.mpr (pow_pos (zero_lt_one.trans_le p.1) 2))
  refine ⟨GS,FS,P.actual_mp_manifold_ext_original_equations,hLor,V,H,?_⟩
  have C := P.actual_mp_manifold_has_physical_clock_geometry (univ:Set P.actualMPExteriorOpen)
  have TC : Continuous (fun x:((univ:Set P.actualMPExteriorOpen))=>axisRead 0 x.val.val) :=
    (axisRead 0).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact actual_global_hyperbolicity_from_same_clock_and_compact_slabs GS hLor V H isOpen_univ TC
    actual_mp_axis_cost_nonneg C (P.actual_mp_manifold_same_diamond_in_true_compact_slab _ (fun _=>mem_univ _))

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.actual_mp_axis_cost_nonneg
#print axioms EMClassification.MPCenters.actual_mp_cartesian_ambient_distance_controlled_by_same_native_slots
#print axioms EMClassification.MPCenters.actual_mp_manifold_has_physical_clock_geometry
#print axioms EMClassification.MPCenters.actual_mp_original_punctured_native_exterior_globally_hyperbolic
