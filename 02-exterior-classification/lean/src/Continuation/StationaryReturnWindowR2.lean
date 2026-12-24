import C30RLead14MovingUniformR2
import C30RLead14StationaryProjectionR2
import TOD4_GRAPH_ACTUAL_TILTED_COMMON_STATIONARY_INVERSE_WINDOW

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 0 in
/-- One common inverse window follows from convergence of the actual
derivatives on compact subsets of the small graph room. Neither an
independent inverse chart nor a uniform invertibility estimate is
supplied for the late graphs. -/
theorem c30rLead14_compact_derivative_convergence_pays_the_common_return_window
    (U : Set SpaceModel) (UO : IsOpen U)
    (F : ℕ→SpaceModel→SpaceModel) (G : SpaceModel→SpaceModel) (x : SpaceModel) (X : x∈U)
    (GS : ContDiffOn ℝ 1 G U) (FS : ∀ n y,y∈U→DifferentiableAt ℝ (F n) y)
    (J : SpaceModel≃L[ℝ]SpaceModel) (GJ : HasFDerivAt G J.toContinuousLinearMap x)
    (dConv : ∀ K : Set SpaceModel, IsCompact K → K ⊆ U →
      ∀ e>0,∀ᶠ n in atTop,∀ y∈K,dist (fderiv ℝ (F n) y) (fderiv ℝ G y) < e)
    (val : Tendsto (fun n=>F n x) atTop (𝓝 (G x))) :
    ∃ r>0, ∃ R>0,∃ I : OpenPartialHomeomorph SpaceModel SpaceModel,
      I.source=ball x (2*r) ∧ ball x (2*r)⊆U ∧ (∀ z,I z=G z) ∧ ball (G x) R⊆I.target ∧
      ∃ C : NNReal,∀ᶠ n in atTop,∃ I' : OpenPartialHomeomorph SpaceModel SpaceModel,
        I'.source=I.source ∧ (∀ z,I' z=F n z) ∧ ball (G x) R⊆I'.target ∧
        ∀ y∈ball (G x) R,dist (I'.symm y) (I.symm y)≤C*dist y (F n (I.symm y)) := by
  let L := J.symm.toContinuousLinearMap
  have JNe : L ≠ 0 := by
    intro Z
    have V : (endUnitAxis (0 : Ix3)) ≠ 0 := by
      have N : ‖endUnitAxis (0 : Ix3)‖=1 := by
        rw [endUnitAxis_basis]
        exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one _
      intro h
      rw [h,norm_zero] at N
      exact zero_ne_one N
    have E := congrArg (fun D : SpaceModel→L[ℝ]SpaceModel => D (endUnitAxis (0 : Ix3))) Z
    change J.symm (endUnitAxis (0 : Ix3))=0 at E
    exact V (J.symm.injective (E.trans J.symm.map_zero.symm))
  have hLp : 0<‖L‖₊ := NNReal.coe_pos.mp (norm_pos_iff.mpr JNe)
  let k : NNReal := ‖L‖₊⁻¹
  have k0 : 0<(k:ℝ) := NNReal.coe_pos.mpr (inv_pos.mpr hLp)
  let c : NNReal := ⟨(k:ℝ)/2,(half_pos k0).le⟩
  have csmall : c<‖J.symm.toContinuousLinearMap‖₊⁻¹ := by
    apply NNReal.coe_lt_coe.mp
    change (k:ℝ)/2 < (k:ℝ)
    exact half_lt_self k0
  have cp : 0<(c:ℝ) := half_pos k0
  have ep : 0<(c:ℝ)/2 := half_pos cp
  have gC : ContinuousAt (fderiv ℝ G) x :=
    ((GS.fderiv_of_isOpen UO (m:=0) (by norm_num)).continuousOn).continuousAt (UO.mem_nhds X)
  have sm : ∀ᶠ y in 𝓝 x, y∈U ∧ dist (fderiv ℝ G y) J.toContinuousLinearMap < (c:ℝ)/2 := by
    have c' : Tendsto (fderiv ℝ G) (𝓝 x) (𝓝 J.toContinuousLinearMap) := GJ.fderiv ▸ gC.tendsto
    filter_upwards [UO.eventually_mem X,c'.eventually (ball_mem_nhds _ ep)] with y Y D
    exact ⟨Y,D⟩
  obtain ⟨d,d0,core⟩ := Metric.mem_nhds_iff.mp sm
  let r := d/4
  have r0 : 0<r := div_pos d0 (by norm_num)
  have clos : closedBall x (2*r)⊆ball x d := closedBall_subset_ball (by dsimp [r]; linarith only [d0])
  have KU : closedBall x (2*r)⊆U := fun y Y => (core (clos Y)).1
  have smallG (y : SpaceModel) (Y : y∈closedBall x (2*r)) :
      dist (fderiv ℝ G y) J.toContinuousLinearMap < (c:ℝ)/2 := (core (clos Y)).2
  have A (y : SpaceModel) (Y : y∈ball x (2*r)) : y∈U := KU (ball_subset_closedBall Y)
  have gApprox := actualGraph_stationary_projection_approximates_its_same_linear_block G J x (2*r) c
    (fun y Y=>((GS y (A y Y)).contDiffAt (UO.mem_nhds (A y Y))).differentiableAt (by norm_num))
    (fun y Y=>by
      rw [← dist_eq_norm]
      exact (smallG y (ball_subset_closedBall Y)).le.trans (by linarith only [cp]))
  have fApprox : ∀ᶠ n in atTop,ApproximatesLinearOn (F n) J.toContinuousLinearMap (ball x (2*r)) c := by
    filter_upwards [dConv (closedBall x (2*r)) (isCompact_closedBall _ _) KU ((c:ℝ)/2) ep] with n N
    apply actualGraph_stationary_projection_approximates_its_same_linear_block (F n) J x (2*r) c
      (fun y Y=>FS n y (A y Y))
    intro y Y
    have CY := ball_subset_closedBall Y
    rw [←dist_eq_norm]
    have D := dist_triangle (fderiv ℝ (F n) y) (fderiv ℝ G y) J.toContinuousLinearMap
    linarith only [D,N y CY,smallG y CY]
  obtain ⟨R,R0,I,IS,E,IT,FD⟩ :=
    actualGraph_same_tilted_family_has_one_stationary_inverse_window F G x r r0 J c csmall gApprox fApprox val
  exact ⟨r,r0,R,R0,I,IS,A,E,IT,((‖J.symm.toContinuousLinearMap‖₊⁻¹-c)⁻¹ : NNReal),
    FD.mono (fun n H => by simpa only [IS] using H)⟩

/-- For the centered actual affine tilt w, a physical lower lapse price
supplies the invertible derivative of this same old stationary projection. -/
theorem c30rLead14_actual_projection_after_positive_lapse
    (Gm : ℝ → Cov2) (s : ℝ) (v : SpaceModel)
    (u : ℕ → SpaceModel → ℝ) (w : SpaceModel → ℝ) (x : SpaceModel)
    (U : Set SpaceModel) (UO : IsOpen U) (X : x∈U) (wC : ContDiffOn ℝ ∞ w U)
    (uD : ∀ n y,y∈U→DifferentiableAt ℝ (u n) y)
    (S : (Gm s (actualGraphTiltedRepackImmersion w x)).transpose =
      Gm s (actualGraphTiltedRepackImmersion w x))
    (D : IsUnit (Gm s (actualGraphTiltedRepackImmersion w x)).det)
    (m e : ℝ) (m₀ : 0<m) (e₀ : 0<e)
    (p : m≤actualGraphNativeFullJetPressure (Gm s) (actualGraphFullJetDisplay w x))
    (lo : e≤c30rLead14SignedLapseAtJointJet Gm (actualGraphAffineTiltedKillingColumn v)
      (s,actualGraphFullJetDisplay w x))
    (moving : ∀ y∈U,∀ a : ℕ→SpaceModel,Tendsto a atTop (𝓝 y) →
      Tendsto (fun n=>actualGraphFullJetDisplay (u n) (a n)) atTop (𝓝 (actualGraphFullJetDisplay w y))) :
    let F := fun n y=>y+u n y • v
    let G := fun y=>y+w y • v
    ∃ r>0, ∃ R>0,∃ I : OpenPartialHomeomorph SpaceModel SpaceModel,
      I.source=ball x (2*r) ∧ ball x (2*r)⊆U ∧ (∀ z,I z=G z) ∧ ball (G x) R⊆I.target ∧
      ∃ C : NNReal,∀ᶠ n in atTop,∃ I' : OpenPartialHomeomorph SpaceModel SpaceModel,
        I'.source=I.source ∧ (∀ z,I' z=F n z) ∧ ball (G x) R⊆I'.target ∧
        ∀ y∈ball (G x) R,dist (I'.symm y) (I.symm y)≤C*dist y (F n (I.symm y)) := by
  intro F G
  have WS (y : SpaceModel) (Y : y∈U) : DifferentiableAt ℝ w y :=
    ((wC y Y).contDiffAt (UO.mem_nhds Y)).differentiableAt (by simp)
  obtain ⟨J,JD,_⟩ := c30rLead14_positive_physical_lapse_pays_the_actual_stationary_projection_inverse
      Gm s v w x (WS x X) S D m e m₀ e₀ p lo
  have sameDF (n : ℕ) (y : SpaceModel) (Y : y∈U) :
      fderiv ℝ (F n) y=ContinuousLinearMap.id ℝ SpaceModel+(fderiv ℝ (u n) y).smulRight v :=
    ((hasFDerivAt_id y).add ((uD n y Y).hasFDerivAt.smul_const v)).fderiv
  have sameDG (y : SpaceModel) (Y : y∈U) :
      fderiv ℝ G y=ContinuousLinearMap.id ℝ SpaceModel+(fderiv ℝ w y).smulRight v :=
    ((hasFDerivAt_id y).add ((WS y Y).hasFDerivAt.smul_const v)).fderiv
  have DG : ContDiffOn ℝ 1 G U := (contDiffOn_id.add (wC.smul contDiffOn_const)).of_le (by simp)
  have DF (n : ℕ) (y : SpaceModel) (Y : y∈U) : DifferentiableAt ℝ (F n) y :=
    differentiableAt_id.add ((uD n y Y).smul (differentiableAt_const v))
  have centerW : Tendsto (fun n=>u n x) atTop (𝓝 (w x)) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (moving x X (fun _=>x) tendsto_const_nhds)
  have center : Tendsto (fun n=>F n x) atTop (𝓝 (G x)) :=
    tendsto_const_nhds.add (centerW.smul tendsto_const_nhds)
  apply c30rLead14_compact_derivative_convergence_pays_the_common_return_window U UO F G x X DG DF J JD _ center
  intro K Kc KU δ δ0
  have p0 : 0 < 1 + ‖v‖ := by positivity
  let δ' := δ / (1+‖v‖)
  have δ'0 : 0<δ' := div_pos δ0 p0
  filter_upwards [c30rLead14_same_moving_jet_controls_value_and_operator_derivative_on_compacts
      U K UO Kc KU u w wC moving δ' δ'0] with n N
  intro y Y
  have yd : ‖fderiv ℝ (u n) y - fderiv ℝ w y‖ < δ' := by
    rw [←dist_eq_norm]
    have Q := N y Y
    rw [Prod.dist_eq] at Q
    exact (le_max_right _ _).trans_lt Q
  let A := fderiv ℝ (u n) y - fderiv ℝ w y
  have E : fderiv ℝ (F n) y - fderiv ℝ G y=A.smulRight v := by
    rw [sameDF n y (KU Y),sameDG y (KU Y)]
    ext b
    simp only [A,_root_.sub_apply,_root_.add_apply,ContinuousLinearMap.smulRight_apply,sub_smul]
    abel
  rw [dist_eq_norm,E]
  have bd : ‖A.smulRight v‖≤δ'*‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg δ'0.le (norm_nonneg _))
    intro b
    rw [ContinuousLinearMap.smulRight_apply,norm_smul]
    have q : ‖A b‖≤δ'*‖b‖ :=
      (A.le_opNorm b).trans (mul_le_mul_of_nonneg_right yd.le (norm_nonneg b))
    calc
      _≤(δ'*‖b‖)*‖v‖ := mul_le_mul_of_nonneg_right q (norm_nonneg _)
      _=_ := by ring
  refine bd.trans_lt ?_
  dsimp only [δ']
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ p0).mpr (by nlinarith only [δ0])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_compact_derivative_convergence_pays_the_common_return_window
#print axioms EMClassification.Tod4.c30rLead14_actual_projection_after_positive_lapse
