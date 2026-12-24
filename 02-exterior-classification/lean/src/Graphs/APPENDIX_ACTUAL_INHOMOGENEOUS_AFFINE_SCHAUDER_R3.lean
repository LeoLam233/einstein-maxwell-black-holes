import TOD4_GRAPH_ACTUAL_LOCAL_HOLDER_SCALAR_DIVERGENCE_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_AFFINE_CORRECTED_C2_HOLDER_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_CANCEL_TRUE_SCALAR_BY_DIVERGENCE_R2

/-! A local linearized actual graph equation with nonzero
scalar source has the same C²,α gain. The signed source joins
the genuinely transported lower source, not the leading
matrix, and is not differentiated. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem actualGraph_affine_actual_weak_with_scalar_source_Holder_Hessian
    (z : SpaceModel) (d ell α B : ℝ) (hd : 0<d) (he : 0<ell) (α₀ : 0<α) (α₁ : α<1) (B₀ : 0≤B)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ) (u g : SpaceModel→ℝ)
    (a : ∀ i j,ContDiffOn ℝ 1 (fun y=>A y i j) (ball z (2*d)))
    (c : ∀ i,ContDiffOn ℝ 1 (C i) (ball z (2*d)))
    (uC : ContDiffOn ℝ 1 u (ball z (2*d)))
    (sym : ∀ x∈closedBall z d,∀ i j,A x i j=A x j i)
    (E : ∀ x∈closedBall z d,∀ v : SpaceModel,ell*‖v‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,A x i j*v j)*v i)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest ⟨ball z d,isOpen_ball⟩ φ→
      Integrable (stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C u i y) g φ) volume ∧
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C u i y) g φ x)=0)
    (uH : ActualGraphLocalScalarHolderBound (closedBall z d) α B u)
    (vH : ∀ j,ActualGraphLocalScalarHolderBound (closedBall z d) α B (actualGraphAxisDerivative j u))
    (aH : ∀ i j,ActualGraphLocalScalarHolderBound (closedBall z d) α B (fun y=>A y i j))
    (gH : ActualGraphLocalScalarHolderBound (closedBall z (2*d)) α B g)
    (sH : ActualGraphLocalScalarHolderBound (closedBall z d) α B
      (fun x=>g x+actualGraphAffineSlopeSource A C (fun j=>actualGraphAxisDerivative j u) x)) :
    ∃ ρ>0,∃ D≥0,ContDiffOn ℝ 2 u (ball z ρ) ∧
      ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α D (fun x=>graphCoreHessian u x i j) := by
  let Ω : Opens SpaceModel := ⟨ball z d,isOpen_ball⟩
  obtain ⟨V,vC,tr,_⟩ := actualGraph_local_Holder_scalar_has_C1_Holder_divergence g z d α B hd α₀ α₁ B₀ gH
  let C' := fun i x=>C i x-V i x
  have c' (i : Ix3) : ContDiffOn ℝ 1 (C' i) (ball z (2*d)) := (c i).sub (vC i).contDiffOn
  have W := actualGraph_actual_scalar_source_to_corrected_weak_flux Ω
    (fun y i=>actualGraphOriginalAffineRow A C u i y) g V vC
    (fun x hx=>tr x (ball_subset_closedBall hx)) weak
  have W' (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest Ω φ) :
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C' u i y)
        (fun _=>0) φ x)=0 := by
    have e : (fun y i=>actualGraphOriginalAffineRow A C u i y-V i y)=
        (fun y i=>actualGraphOriginalAffineRow A C' u i y) := by
      funext y i
      unfold actualGraphOriginalAffineRow C'
      ring
    rw [←e]
    exact W φ hφ
  have s' : ActualGraphLocalScalarHolderBound (closedBall z d) α B
      (actualGraphAffineSlopeSource A C' (fun j=>actualGraphAxisDerivative j u)) := by
    have Er (x : SpaceModel) (hx : x∈closedBall z d) :
        actualGraphAffineSlopeSource A C' (fun j=>actualGraphAxisDerivative j u) x=
          g x+actualGraphAffineSlopeSource A C (fun j=>actualGraphAxisDerivative j u) x := by
      have hxb : x∈ball z (2*d) := closedBall_subset_ball (by linarith only [hd]) hx
      have P (i : Ix3) :
          chartDirectional (endUnitAxis i) (C' i) x=
            chartDirectional (endUnitAxis i) (C i) x-chartDirectional (endUnitAxis i) (V i) x := by
        have D := ((c i).contDiffAt (isOpen_ball.mem_nhds hxb)).differentiableAt (by norm_num)
        change fderiv ℝ (C i-V i) x (endUnitAxis i)=_
        rw [fderiv_sub D ((vC i).contDiffAt.differentiableAt (by norm_num)),_root_.sub_apply]
        rfl
      unfold actualGraphAffineSlopeSource
      simp_rw [P,←add_sub_assoc,Finset.sum_sub_distrib]
      have t : (∑ i : Ix3,chartDirectional (endUnitAxis i) (V i) x)=g x := tr x hx
      rw [t]
      ring
    exact ⟨fun x hx=>by rw [Er x hx]; exact sH.1 x hx,
      fun x hx y hy=>by rw [Er x hx,Er y hy]; exact sH.2 x hx y hy⟩
  exact actualGraph_same_affine_corrected_weak_Holder_Hessian z d ell α B hd he α₀ α₁ B₀
    A C' u a c' uC sym E W' uH vH aH s'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_affine_actual_weak_with_scalar_source_Holder_Hessian
