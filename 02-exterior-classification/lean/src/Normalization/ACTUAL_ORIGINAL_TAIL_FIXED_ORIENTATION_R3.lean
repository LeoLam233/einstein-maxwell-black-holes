import TOD2_NORM_ACTUAL_ORIGINAL_TAIL_ORIENTATION_COCYCLE

namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_tail_det_continuous_in_fixed_ambient_chart
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z:SpaceTimeModel)
    (X:H.R<‖(normOriginalTailFrame.symm z).2‖)
    (hp:H.normTailPhysicalPoint z∈(extChartAt STModel p).source) :
    ContinuousAt (H.normTailRealJacobianDet p) z := by
  let J:=fun w=>writtenCoordMatrix (fderiv ℝ (H.normRealTailChart p) w)
  have R := (H.norm_real_tailChart_CTop p z X hp).fderiv_right (m:=∞) (by simp)
  have hC (i j:Ix4) : ContinuousAt (fun t=>J t i j) z :=
    (axisRead i).continuous.continuousAt.comp
      (R.clm_apply (g:=fun _=>eAxis j) contDiffAt_const).continuousAt
  change ContinuousAt (fun t=>(J t).det) z
  classical
  simp only [Matrix.det_apply']
  have hP (σ:Equiv.Perm Ix4) (D:Finset Ix4) :
      ContinuousAt (fun t:SpaceTimeModel=>∏ i∈D,J t (σ i) i) z := by
    induction D using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using continuousAt_const (y:=(1:ℝ))
    | @insert i D hi hD =>
      simp only [Finset.prod_insert hi]
      exact (hC (σ i) i).mul hD
  let v (σ:Equiv.Perm Ix4) (t:SpaceTimeModel) : ℝ := ((σ.sign:ℤ):ℝ)*∏ i:Ix4,J t (σ i) i
  have hV (D:Finset (Equiv.Perm Ix4)) : ContinuousAt (fun t=>∑ σ∈D,v σ t) z := by
    induction D using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const (y:=(0:ℝ))
    | @insert σ D hσ ih =>
      simp only [Finset.sum_insert hσ]
      exact (continuousAt_const.mul (hP σ Finset.univ)).add ih
  exact hV Finset.univ

theorem ClassificationInput.norm_actual_tail_chosen_transfer_sign_locally_constant
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (z:SpaceTimeModel) (X:H.R<‖(normOriginalTailFrame.symm z).2‖)
    (F:H.TailFloor (normOriginalTailFrame.symm z).2) :
    ∀ᶠ w in 𝓝 z, H.normTailActualTransferSign o (H.normTailPhysicalPoint w) w =
      H.normTailActualTransferSign o (H.normTailPhysicalPoint z) z := by
  let p:=H.normTailPhysicalPoint z
  let e:=extChartAt STModel p
  let Y:=H.normRealTailChart p
  have hp : p∈e.source:=mem_extChartAt_source p
  have Z : Y z∈e.target:=e.map_source hp
  have DO : e.symm (Y z)∈H.outside := by
    rw [show Y z=e p from rfl,e.left_inv hp]
    exact H.norm_actual_tail_physical_point_mem_outside z X
  have J0 : H.normTailRealJacobianDet p z≠0 := by
    unfold ClassificationInput.normTailRealJacobianDet
    rw [actualOrientationJacobian_matrix_eq_flux]
    exact H.norm_real_tailChart_matrix_nonsingular p z X F hp
  have C : ContinuousAt Y z := (H.norm_real_tailChart_CTop p z X hp).continuousAt
  have U : IsOpen {w:SpaceTimeModel|H.R<‖(normOriginalTailFrame.symm w).2‖} :=
    isOpen_lt continuous_const (continuous_snd.comp normOriginalTailFrame.symm.continuous).norm
  have UU : ∀ᶠ w in 𝓝 z,H.R<‖(normOriginalTailFrame.symm w).2‖:=U.mem_nhds X
  have V := (H.norm_tail_physical_point_continuousAt z X).eventually
    ((isOpen_extChartAt_source p).mem_nhds hp)
  have C₁ := (orientationSign_germ H.actualOutside_isOpen o p (Y z) Z DO).comp_tendsto C
  have C₂ := rest_mass_actual_det_orientation_locally_constant (H.normTailRealJacobianDet p) z
    (H.norm_actual_tail_det_continuous_in_fixed_ambient_chart p z X hp) J0
  filter_upwards [UU,V,C₁,C₂] with w W D S₁ S₂
  rw [H.norm_actual_tail_transfer_sign_changes_no_ambient_chart o p (H.normTailPhysicalPoint w) w W D
      (mem_extChartAt_source _)]
  unfold ClassificationInput.normTailActualTransferSign
  exact congrArg₂ (· * ·) S₁ S₂

theorem norm_actual_raw_far_full_chart_path_connected (R:ℝ) (H:0≤R) :
    IsPathConnected {z:SpaceTimeModel|R<‖(normOriginalTailFrame.symm z).2‖} := by
  let O : Set (ℝ×SpaceModel):=(univ:Set ℝ)×ˢ{u:SpaceModel|R<‖u‖}
  have O0 : IsPathConnected O := isPathConnected_univ.prod (actualFarSpatialTail_pathConnected R H)
  have E : normOriginalTailFrame '' O={z:SpaceTimeModel|R<‖(normOriginalTailFrame.symm z).2‖} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change R<‖(normOriginalTailFrame.symm (normOriginalTailFrame x)).2‖
      rw [normOriginalTailFrame.symm_apply_apply]
      exact hx.2
    · intro Z
      exact ⟨normOriginalTailFrame.symm z,⟨mem_univ _,Z⟩,normOriginalTailFrame.apply_symm_apply z⟩
  have I := O0.image normOriginalTailFrame.continuous
  rwa [E] at I

theorem ClassificationInput.norm_actual_tail_fixed_same_orientation
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (R:ℝ) (RH:H.R≤R) (Floor:∀x:SpaceModel,R<‖x‖→H.TailFloor x) :
    ∃ σ:ℝ,(σ=1∨σ= -1) ∧
      ∀ z:SpaceTimeModel,R<‖(normOriginalTailFrame.symm z).2‖→
      ∀ p:M,H.normTailPhysicalPoint z∈(extChartAt STModel p).source→
        H.normTailActualTransferSign o p z=σ := by
  let U:={z:SpaceTimeModel|R<‖(normOriginalTailFrame.symm z).2‖}
  let σ:=fun z=>H.normTailActualTransferSign o (H.normTailPhysicalPoint z) z
  have UO : IsOpen U :=
    isOpen_lt continuous_const (continuous_snd.comp normOriginalTailFrame.symm.continuous).norm
  have R0 : 0≤R := (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le.trans RH
  have HP : IsPathConnected U := norm_actual_raw_far_full_chart_path_connected R R0
  obtain ⟨z,Z⟩ := HP.nonempty
  have H₁ (w) (W:w∈U) : σ w=1∨σ w= -1 :=
    H.norm_actual_tail_transfer_sign_unit o (H.normTailPhysicalPoint w) w
      (RH.trans_lt W) (Floor _ W) (mem_extChartAt_source _)
  have H₂ (w) (W:w∈U) : ∀ᶠ u in 𝓝 w, σ u=σ w :=
    H.norm_actual_tail_chosen_transfer_sign_locally_constant o w (RH.trans_lt W) (Floor _ W)
  refine ⟨σ z,H₁ z Z,fun w W p hp=>?_⟩
  have T := norm_actual_orientation_one_sign_on_connected_domain UO HP.isConnected.isPreconnected σ H₁ H₂ Z w W
  exact (H.norm_actual_tail_transfer_sign_changes_no_ambient_chart o (H.normTailPhysicalPoint w) p w
    (RH.trans_lt W) (mem_extChartAt_source _) hp).trans T

end
end EMClassification
#print axioms EMClassification.norm_actual_raw_far_full_chart_path_connected
#print axioms EMClassification.ClassificationInput.norm_actual_tail_chosen_transfer_sign_locally_constant
#print axioms EMClassification.ClassificationInput.norm_actual_tail_fixed_same_orientation
