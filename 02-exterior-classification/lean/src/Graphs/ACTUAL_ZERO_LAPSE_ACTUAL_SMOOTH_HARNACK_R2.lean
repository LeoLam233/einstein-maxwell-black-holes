import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NATIVE_WEAK_MINIMUM
import TOD4_HORIZONTAL_CONTACT_PHYSICAL_ELLIPTIC_R3

/-! The Jacobi equation on the same induced chart forces the
actual nonnegative restricted lapse to vanish near its zero.
No compact bounds, weak equation or cutoff are separate inputs. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 2500000 in
theorem actualGraph_native_Killing_lapse_local_vanishing_from_actual_Jacobi
    (h : SpatialCov2) (q Q : SpaceModel→ℝ) (R₀ : ℝ) (Rpos : 0<R₀)
    (qzero : q 0=0)
    (hS : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) (ball (0:SpaceModel) R₀))
    (hSym : ∀ x∈ball (0:SpaceModel) R₀,(h x).transpose=h x)
    (hdet : ∀ x∈ball (0:SpaceModel) R₀,0<(h x).det)
    (hFrame : ∀ x∈ball (0:SpaceModel) R₀,∃ E : Matrix Ix3 Ix3 ℝ,IsUnit E.det ∧ E.transpose*h x*E=1)
    (qS : ContDiffOn ℝ ∞ q (ball (0:SpaceModel) R₀))
    (QS : ContDiffOn ℝ ∞ Q (ball (0:SpaceModel) R₀))
    (q₀ : ∀ x∈ball (0:SpaceModel) R₀,0≤q x)
    (e : ∀ x∈ball (0:SpaceModel) R₀,actualHorizontalIntrinsicLaplacian h q x=Q x*q x) :
    ∃ r>0,EqOn q 0 (ball (0:SpaceModel) r) := by
  let U := ball (0:SpaceModel) R₀
  let d := min (R₀/8) (1/2)
  have D : 0<d := lt_min (by positivity) (by norm_num)
  have D₁ : d≤1 := (min_le_right _ _).trans (by norm_num)
  have D₂ : d≤R₀/8 := min_le_left _ _
  have R : 2*d<R₀ := by linarith only [D₂,Rpos]
  let s := (2*d+R₀)/2
  have ds : 2*d<s := by dsimp [s];linarith only [R]
  have s₀ : 0<s := (show 0<2*d by positivity).trans ds
  have sR : s<R₀ := by dsimp [s];linarith only [R]
  let K := closedBall (0:SpaceModel) (2*d)
  let μ := (volume : Measure SpaceModel).restrict K
  have hKU : K⊆U := closedBall_subset_ball R
  have kc : IsCompact K := isCompact_closedBall _ _
  let ρ := actualHorizontalChartDensity h
  let I := actualHorizontalInverseMetric h
  let Z := contactCoordinateRaised I q
  have hI (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>I y i j) U :=
    actualMatrix_inverse_coefficient_contDiffOn U h hS (fun y Y=>(hdet y Y).ne') i j
  have hρ : ContDiffOn ℝ ∞ ρ U :=
    (actualMatrix_det_contDiffOn U h hS).sqrt (fun y Y=>(hdet y Y).ne')
  have Dq : ContDiffOn ℝ ∞ (fderiv ℝ q) U := qS.fderiv_of_isOpen isOpen_ball (by simp)
  have hZ (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>Z y i) U := by
    unfold Z contactCoordinateRaised
    have QZ (j : Ix3) : ContDiffOn ℝ ∞ (fun x=>I x i j*fderiv ℝ q x (horizontalSpatialAxis j)) U :=
      (hI i j).mul (Dq.clm_apply contDiffOn_const)
    simpa only [Fin.sum_univ_three] using ((QZ 0).add (QZ 1)).add (QZ 2)
  have l (y : SpaceModel) (Y : y∈U) :
      (∑ i : Ix3,fderiv ℝ (fun z=>actualGraphNativeJacobiFlux h q z i) y
        (horizontalSpatialAxis i))=ρ y*(Q y*q y) :=
    actualGraph_true_lapse_Jacobi_densitized_on_same_induced_metric h q Q y (hdet y Y)
      (fun i j=>((hS i j).contDiffAt (isOpen_ball.mem_nhds Y)).differentiableAt (by simp))
      ((isOpen_ball.eventually_mem Y).mono hSym)
      (fun i=>((hZ i).contDiffAt (isOpen_ball.mem_nhds Y)).differentiableAt (by simp)) (e y Y)
  obtain ⟨W⟩ := actualGraph_make_Jacobi_weak_ball_with_same_native_lapse h q Q (2*d) s R₀ ds s₀ sR
    qS q₀ (fun i=>hρ.mul (hZ i)) (hρ.mul (QS.mul qS)) l
  have aC (i j : Ix3) :
      ContinuousOn (fun x=>actualGraphNativeJacobiCoefficient h x i j) K :=
    ((hρ.mul (hI i j)).continuousOn).mono hKU
  have bC : ContinuousOn (fun x=>ρ x*Q x) K := (hρ.mul QS).continuousOn.mono hKU
  obtain ⟨C,C₀,CE⟩ := actualContact_principal_elliptic_on_compact h ρ (fun _=>(1/2:ℝ)) K kc
    (hρ.continuousOn.mono hKU) continuousOn_const
    (fun x X=>Real.sqrt_pos.mpr (hdet x (hKU X))) (fun _ _=>by norm_num)
    (fun i j=>(hI i j).continuousOn.mono hKU) (fun x X=>hFrame x (hKU X))
  obtain ⟨M,M₀,MA⟩ := horizon_finite_family_uniform_bound_on_compact
    (fun ij : Ix3×Ix3=>fun x=>actualGraphNativeJacobiCoefficient h x ij.1 ij.2) kc
    (fun ij=>aC ij.1 ij.2)
  obtain ⟨N,Nb⟩ := kc.exists_bound_of_continuousOn bC
  have AK : ∀ᵐ x ∂μ,x∈K := ae_restrict_mem measurableSet_closedBall
  have A (x : SpaceModel) (X : x∈K) (a : SpaceModel) :
      C*‖a‖^2≤∑ i : Ix3,(∑ j : Ix3,actualGraphNativeJacobiCoefficient h x i j*a j)*a i := by
    simpa only [actualContactPrincipalMatrix,actualGraphNativeJacobiCoefficient,
      show (2:ℝ)*(1/2)=1 by norm_num,div_one] using CE x X a
  refine ⟨d/4,by positivity,
    actualGraph_same_native_Jacobi_lapse_zero_on_inner_ball h q Q d C M (max 0 N)
      D D₁ C₀ M₀ (le_max_left _ _) W qzero
      (fun i j=>(aC i j).aestronglyMeasurable measurableSet_closedBall)
      (bC.aestronglyMeasurable measurableSet_closedBall)
      (AK.mono (fun x X i j=>MA (i,j) x X)) ?_ (AK.mono A)⟩
  exact AK.mono (fun x X=>
    (show |ρ x*Q x|≤N by simpa only [Real.norm_eq_abs] using Nb x X).trans (le_max_right _ _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_native_Killing_lapse_local_vanishing_from_actual_Jacobi
