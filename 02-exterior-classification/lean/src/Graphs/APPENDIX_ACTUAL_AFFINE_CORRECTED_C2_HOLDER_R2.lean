import TOD4_GRAPH_APPENDIX_ACTUAL_AFFINE_H2_MATERIAL_R4
import TOD4_SCHAUDER_ACTUAL_ORIGINAL_SAME_HOLDER_HESSIAN_R6
import TOD4_GRAPH_APPENDIX_ACTUAL_HOLDER_LOCAL_L2

/-! One physical step of graph bootstrapping with a genuinely
C¹ lower flux. In particular it accepts C minus the actual Newton
gradient and leaves the original principal F_p unchanged. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 1300000 in
theorem actualGraph_same_affine_corrected_weak_Holder_Hessian
    (z : SpaceModel) (d ell α B : ℝ) (hd : 0<d) (he : 0<ell) (α₀ : 0<α) (α₁ : α<1) (B₀ : 0≤B)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (a : ∀ i j,ContDiffOn ℝ 1 (fun y=>A y i j) (ball z (2*d)))
    (c : ∀ i,ContDiffOn ℝ 1 (C i) (ball z (2*d)))
    (uC : ContDiffOn ℝ 1 u (ball z (2*d)))
    (sym : ∀ x∈closedBall z d,∀ i j,A x i j=A x j i)
    (E : ∀ x∈closedBall z d,∀ v : SpaceModel,ell*‖v‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,A x i j*v j)*v i)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest ⟨ball z d,isOpen_ball⟩ φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C u i y)
        (fun _=>0) φ x)=0)
    (uH : ActualGraphLocalScalarHolderBound (closedBall z d) α B u)
    (vH : ∀ j,ActualGraphLocalScalarHolderBound (closedBall z d) α B (actualGraphAxisDerivative j u))
    (aH : ∀ i j,ActualGraphLocalScalarHolderBound (closedBall z d) α B (fun y=>A y i j))
    (gH : ActualGraphLocalScalarHolderBound (closedBall z d) α B
      (actualGraphAffineSlopeSource A C (fun j=>actualGraphAxisDerivative j u))) :
    ∃ ρ>0,∃ D≥0,ContDiffOn ℝ 2 u (ball z ρ) ∧
      ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α D (fun x=>graphCoreHessian u x i j) := by
  obtain ⟨R,hR,Rd,W,wL,du,dw,eq⟩ :=
    actualGraph_affine_true_local_H2_nonderiv z d ell hd he A C u a c uC E weak
  let r := R/2
  have r₀ : 0<r := half_pos hR
  have rr : r<R := half_lt_self hR
  let O := actualGraphAffineBall z R
  let U := actualGraphAffineBall z r
  let v := fun j=>actualGraphAxisDerivative j u
  let src := actualGraphAffineSlopeSource A C v
  let μ := (volume : Measure SpaceModel).restrict U
  have sb : (U : Set SpaceModel)⊆O := ball_subset_ball rr.le
  have cb : closedBall z r⊆closedBall z d := closedBall_subset_closedBall (rr.le.trans Rd)
  have co : closedBall z r⊆ball z (2*d) := cb.trans (closedBall_subset_ball (by linarith only [hd]))
  have read (f : SpaceModel→ℝ) (H : ActualGraphLocalScalarHolderBound (closedBall z d) α B f) :
      ActualGraphLocalScalarHolderBound (closedBall z r) α B f :=
    actualGraph_local_Holder_mono_domain _ _ cb α B f H
  have Iu : MemLp u 2 μ :=
    actualGraph_local_measured_L2_from_true_closedBall_bound z r B u (uC.continuousOn.mono co) (read u uH).1
  have Iv (j : Ix3) : MemLp (v j) 2 μ := by
    have Vc := actualGraph_axis_derivative_local_regular (ball z (2*d)) isOpen_ball j u 0 uC
    exact actualGraph_local_measured_L2_from_true_closedBall_bound z r B (v j) (Vc.continuousOn.mono co)
      (read _ (vH j)).1
  have m : μ≤(volume : Measure SpaceModel).restrict O := Measure.restrict_mono sb le_rfl
  have s : ∀ x∈U,∀ i j,A x i j=A x j i :=
    fun x hx=>sym x (cb (ball_subset_closedBall hx))
  have ep (q : Tangent) (hq : q≠0) : 0<spinPhysicalQuadratic (A z) q := by
    let vq : SpaceModel := WithLp.toLp 2 q
    have nz : vq≠0 := fun e=>hq (congrArg WithLp.ofLp e)
    apply (mul_pos he (sq_pos_of_pos (norm_pos_iff.mpr nz))).trans_le
    refine (E z (mem_closedBall_self hd.le) vq).trans_eq ?_
    unfold spinPhysicalQuadratic
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change A z i j*q j*q i=A z i j*q i*q j
    ring
  have eq' : ∀ᵐ x ∂μ,actualNewtonMatrixContraction A (fun y i j=>W i j y) x=src x :=
    (ae_restrict_iff' U.isOpen.measurableSet).mpr
      (((ae_restrict_iff' O.isOpen.measurableSet).mp eq).mono (fun _ H hx=>H (sb hx)))
  exact actualGraph_original_weak_solution_has_Holder_Hessian z r α B r₀ α₀ α₁ B₀ u src v W A s ep
    (read _ uH) (read _ gH) (fun j=>read _ (vH j)) (fun i j=>read _ (aH i j)) Iu Iv
    (fun i j=>(wL i j).mono_measure m)
    (fun i φ hφ=>du i φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans sb⟩)
    (fun i j φ hφ=>dw i j φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans sb⟩) eq'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_affine_corrected_weak_Holder_Hessian
