import TOD4_GRAPH_ACTUAL_FILLING_FIXED_HOLDER_LINEAR_SCHAUDER_R3
import TOD4_SCHAUDER_ACTUAL_DRIFT_PHYSICAL_UNIFORM_HESSIAN
import TOD4_SCHAUDER_ACTUAL_SMOOTH_BUFFERED_LOWER_PRICES_R2

/-! The actual buffered scalar problem pays all three written
Hölder jet orders in terms of height supremum and source
only. Its radius and constants are chosen before the smooth
approximating height or its forcing. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 3600000 in
theorem actualFilling_native_fixed_chart_full_linear_Holder_price
    (z : SpaceModel) (R α ℓ B D : ℝ) (R₀ : 0<R) (R₁ : R≤1)
    (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ) (B₀ : 0≤B) (D₀ : 0≤D)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ)
    (aH : ∀ i j,ActualGraphLocalScalarHolderBound (ball z R) α B (fun x=>A x i j))
    (bH : ∀ i,ActualGraphLocalScalarHolderBound (ball z R) α D (b i))
    (sym : ∀ x∈ball z R,∀ i j,A x i j=A x j i)
    (ell : ∀ x∈ball z R,∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (A x) (fun i=>v i)) :
    ∃ r>0,∃ C≥0,∀ (u f : SpaceModel→ℝ) (U S : ℝ),0≤U→0≤S→0<U+S→
      ContDiffOn ℝ 2 u (ball z (2*R)) →
      (∀ x∈ball z R,|u x|≤U) →
      ActualGraphLocalScalarHolderBound (ball z R) α S f →
      (∀ x∈ball z R,actualNewtonMatrixContraction A (graphCoreHessian u) x=
        actualGraphDriftCorrectedLoad f b u x) →
      ActualGraphLocalScalarHolderBound (ball z r) α (C*(U+S)) u ∧
      (∀ j,ActualGraphLocalScalarHolderBound (ball z r) α (C*(U+S)) (graphDir (endUnitAxis j) u)) ∧
      ∀ i j,ActualGraphLocalScalarHolderBound (ball z r) α (C*(U+S))
        (fun x=>graphCoreHessian u x i j) := by
  obtain ⟨C₀,C₀p,Hess⟩ := actualGraph_true_interior_uniform_Hessian_with_drift
    α ℓ B D α₀ α₁ ℓ₀ B₀ D₀
  let r₀ := R/8
  let h := R/2
  let t := R/8
  have r₀p : 0<r₀ := by dsimp [r₀]; positivity
  have tp : 0<t := r₀p
  have t1 : t≤1 := by dsimp [t]; linarith only [R₁]
  have aS : closedBall z r₀⊆ball z R := closedBall_subset_ball (by dsimp [r₀];linarith only [R₀])
  have Rsmall : closedBall z r₀⊆ball z h :=
    closedBall_subset_ball (by dsimp [r₀,h];linarith only [R₀])
  let O : Opens SpaceModel := actualGraphAffineBall z r₀
  have Osub : (O:Set SpaceModel)⊆ball z h := ball_subset_closedBall.trans Rsmall
  have aSym : ∀ x∈ball z r₀,∀ i j,A x i j=A x j i :=
    fun x hx=>sym x (aS (ball_subset_closedBall hx))
  have ap (v : Tangent) (nz : v≠0) : 0<spinPhysicalQuadratic (A z) v := by
    let V : SpaceModel := WithLp.toLp 2 v
    have zV : V≠0 := fun h=>nz (by change WithLp.ofLp V=0; rw [h]; rfl)
    exact (mul_pos ℓ₀ (sq_pos_of_pos (norm_pos_iff.mpr zV))).trans_le (ell z (mem_ball_self R₀) V)
  have AB (i j : Ix3) : ActualGraphLocalScalarHolderBound (closedBall z r₀) α B (fun x=>A x i j) :=
    actualGraph_local_Holder_mono_domain _ _ aS _ _ _ (aH i j)
  obtain ⟨σ,σp,C₁,C₁p,Strong⟩ := actualFilling_true_fixed_operator_linear_Holder_Hessian
    z r₀ α B r₀p α₀ α₁ A aSym ap AB
  let r := min σ r₀
  have rp : 0<r := lt_min σp r₀p
  let L := C₀/R^2
  let P := 4/(t*t^α)+6*L*t^(1-α)
  let A₀ := 2+3*P
  let A₁ := 1+6*D*P
  let M := 1+A₀+A₁+P
  have Lp : 0≤L := by dsimp [L]; positivity
  have Pp : 0≤P := by dsimp [P]; positivity
  have Mpos : 0<M := by dsimp [M,A₀,A₁]; positivity
  let Z := M+C₁*M
  have Zp : 0≤Z := by dsimp [Z]; positivity
  refine ⟨r,rp,Z,Zp,?_⟩
  intro u f U S Up Sp US uC uB fH EQ
  let K := L*(U+S)
  let V := 4*(U/(t*t^α))+6*(K*t^(1-α))
  let g := actualGraphDriftCorrectedLoad f b u
  let v := fun j=>graphDir (endUnitAxis j) u
  let w := fun i j x=>graphCoreHessian u x i j
  have Kp : 0≤K := mul_nonneg Lp US.le
  have Vp : 0≤V := by dsimp [V]; positivity
  have hC : ContDiffOn ℝ 2 u (ball z h) :=
    uC.mono (ball_subset_ball (by dsimp [h];linarith only [R₀]))
  have hU : ∀ x∈ball z h,|u x|≤U :=
    fun x hx=>uB x (ball_subset_ball (by dsimp [h];linarith only [R₀]) hx)
  have hH (x : SpaceModel) (hx : x∈ball z h) (i j : Ix3) : |w i j x|≤K := by
    have A := Hess z R R₀ R₁ u f A b U S Up Sp uC uB fH aH bH sym ell EQ x hx i j
    dsimp only [K,L]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos R₀)).mpr (by simpa only [mul_comm] using A)
  have slopes (j : Ix3) : ActualGraphLocalScalarHolderBound (closedBall z r₀) α V (v j) :=
    actualGraph_classical_slope_full_holder_from_original_sup z r₀ h t α U K tp t1
      (by dsimp [r₀,h,t];linarith only [R₀]) α₀ α₁.le Up Kp u hC hU hH j
  have vC (j : Ix3) : ContDiffOn ℝ 1 (v j) (ball z h) :=
    (hC.fderiv_of_isOpen isOpen_ball (m:=1) (by norm_num)).clm_apply contDiffOn_const
  have wC (i j : Ix3) : ContinuousOn (w i j) (ball z h) :=
    ((vC j).fderiv_of_isOpen isOpen_ball (m:=0) (by norm_num)).continuousOn.clm_apply continuousOn_const
  have uH : ActualGraphLocalScalarHolderBound (closedBall z r₀) α (2*U+3*V) u := by
    let O' : Opens SpaceModel := actualGraphAffineBall z (R/4)
    have BB : closedBall z r₀⊆O' := closedBall_subset_ball (by dsimp [r₀];linarith only [R₀])
    have O'h : (O':Set SpaceModel)⊆ball z h := ball_subset_ball (by dsimp [h];linarith only [R₀])
    have sl (x : SpaceModel) (hx : x∈O') (j : Ix3) : |v j x|≤V := by
      have H := actualGraph_classical_slope_full_holder_from_original_sup z (R/4) h t α U K tp t1
        (by dsimp [h,t];linarith only [R₀]) α₀ α₁.le Up Kp u hC hU hH j
      exact H.1 x (ball_subset_closedBall hx)
    exact actualGraph_local_Holder_mono_domain _ _ BB _ _ _
      (actualGraph_Holder_from_native_slope_bound_and_height O' (convex_ball _ _) u
        ((hC.of_le (by norm_num : (1:WithTop ENat)≤2)).mono O'h) α U V α₀ α₁.le Up Vp
        (fun x hx=>hU x (O'h hx)) sl)
  have gH : ActualGraphLocalScalarHolderBound (closedBall z r₀) α (S+6*D*V) g :=
    actualGraph_actual_drift_source_Holder _ α S D V D₀ Vp f b u
      (actualGraph_local_Holder_mono_domain _ _ aS _ _ _ fH)
      (fun j=>actualGraph_local_Holder_mono_domain _ _ aS _ _ _ (bH j)) slopes
  have vbound : V≤P*(U+S) := by
    change 4*(U/(t*t^α))+6*((L*(U+S))*t^(1-α))≤P*(U+S)
    have k := mul_le_mul_of_nonneg_left (show U≤U+S by linarith only [Sp])
      (show 0≤4/(t*t^α) by positivity)
    unfold P
    calc
      _ = (4/(t*t^α))*U+(6*L*t^(1-α))*(U+S) := by ring
      _ ≤ (4/(t*t^α))*(U+S)+(6*L*t^(1-α))*(U+S) := add_le_add_left k _
      _ = _ := by ring
  have uPrice : 2*U+3*V≤M*(U+S) := by
    have K := mul_le_mul_of_nonneg_right (show A₀≤M by dsimp [M,A₁];nlinarith only [Pp,mul_nonneg D₀ Pp]) US.le
    dsimp only [A₀] at K
    nlinarith only [K,vbound,Sp]
  have fPrice : S+6*D*V≤M*(U+S) := by
    have K := mul_le_mul_of_nonneg_right (show A₁≤M by dsimp [M,A₀];nlinarith only [Pp,mul_nonneg D₀ Pp]) US.le
    have V := mul_le_mul_of_nonneg_left vbound (show 0≤6*D by positivity)
    dsimp only [A₁] at K
    nlinarith only [K,V,Up]
  have vPrice : V≤M*(U+S) := vbound.trans (mul_le_mul_of_nonneg_right
    (show P≤M by dsimp [M,A₀,A₁];nlinarith only [Pp,mul_nonneg D₀ Pp]) US.le)
  let Q := M*(U+S)
  have uQ : ActualGraphLocalScalarHolderBound (closedBall z r₀) α Q u :=
    actualGraph_Holder_local_mono_constant _ _ _ Q uPrice _ uH
  have vQ (j : Ix3) : ActualGraphLocalScalarHolderBound (closedBall z r₀) α Q (v j) :=
    actualGraph_Holder_local_mono_constant _ _ _ Q vPrice _ (slopes j)
  have gQ : ActualGraphLocalScalarHolderBound (closedBall z r₀) α Q g :=
    actualGraph_Holder_local_mono_constant _ _ _ Q fPrice _ gH
  have uI := actualGraph_local_measured_L2_from_true_closedBall_bound z r₀ U u
    (hC.continuousOn.mono Rsmall) (fun x hx=>uB x (aS hx))
  have vI (j : Ix3) := actualGraph_local_measured_L2_from_true_closedBall_bound z r₀ V (v j)
    ((vC j).continuousOn.mono Rsmall) (slopes j).1
  have wI (i j : Ix3) := actualGraph_local_measured_L2_from_true_closedBall_bound z r₀ K (w i j)
    ((wC i j).mono Rsmall) (fun x hx=>hH x (Rsmall hx) i j)
  have read (p : SpaceModel→ℝ) (pC : ContDiffOn ℝ 1 p O) (i : Ix3) :
      TestedWeakDerivative volume O (endUnitAxis i) p (graphDir (endUnitAxis i) p) := by
    intro φ T
    have B := actualGraph_integrate_smooth_flux_on_test O (endUnitAxis i) p φ T pC
    change (∫ z,φ z*chartDirectional (endUnitAxis i) p z)=_
    linarith only [B]
  have du (j : Ix3) : TestedWeakDerivative volume O (endUnitAxis j) u (v j) :=
    read u ((hC.of_le (by norm_num : (1:WithTop ENat)≤2)).mono Osub) j
  have dv (i j : Ix3) : TestedWeakDerivative volume O (endUnitAxis i) (v j) (w i j) :=
    read (v j) ((vC j).mono Osub) i
  have law : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict O,
      actualNewtonMatrixContraction A (fun y i j=>w i j y) x=g x :=
    (ae_restrict_mem O.isOpen.measurableSet).mono (fun x hx=>EQ x (aS (ball_subset_closedBall hx)))
  obtain ⟨_,R⟩ := Strong u g v w Q (mul_pos Mpos US) uQ gQ vQ uI vI wI du dv law
  have E : Q≤Z*(U+S) := by
    change M*(U+S)≤(M+C₁*M)*(U+S)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg C₁p Mpos.le)) US.le
  have E' : C₁*Q≤Z*(U+S) := by
    change C₁*(M*(U+S))≤(M+C₁*M)*(U+S)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left Mpos.le) US.le
  have sub : ball z r⊆closedBall z r₀ := (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
  have sub' : ball z r⊆ball z σ := ball_subset_ball (min_le_left _ _)
  refine ⟨?_,fun j=>?_,fun i j=>?_⟩
  · exact actualGraph_local_Holder_mono_domain _ _ sub _ _ _
      (actualGraph_Holder_local_mono_constant _ _ _ _ E _ uQ)
  · exact actualGraph_local_Holder_mono_domain _ _ sub _ _ _
      (actualGraph_Holder_local_mono_constant _ _ _ _ E _ (vQ j))
  · exact actualGraph_local_Holder_mono_domain _ _ sub' _ _ _
      (actualGraph_Holder_local_mono_constant _ _ _ _ E' _ (R i j))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_fixed_chart_full_linear_Holder_price