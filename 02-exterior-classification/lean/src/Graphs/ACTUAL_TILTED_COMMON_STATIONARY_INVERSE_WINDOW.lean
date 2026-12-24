import TOD4_GRAPH_ACTUAL_TILTED_STATIONARY_PROJECTION_INVERSE_R2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-! True positive lapse makes the spatial derivative nonsingular.
Quantitative inversion on one fixed tilted box then covers
one stationary window for the limit and every late graph, and
compares their actual inverse points without choosing different
base points or issuing an unrelated global inverse. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology NNReal
noncomputable section

theorem actualGraph_stationary_projection_approximates_its_same_linear_block
    (F : SpaceModel→SpaceModel) (J : SpaceModel≃L[ℝ]SpaceModel)
    (x : SpaceModel) (r : ℝ) (c : ℝ≥0)
    (D : ∀ y∈ball x r,DifferentiableAt ℝ F y)
    (E : ∀ y∈ball x r,‖fderiv ℝ F y-J.toContinuousLinearMap‖≤c) :
    ApproximatesLinearOn F J.toContinuousLinearMap (ball x r) c := by
  intro a ha b hb
  let g := fun y=>F y-J y
  have gD (y : SpaceModel) (hy : y∈ball x r) :
      HasFDerivAt g (fderiv ℝ F y-J.toContinuousLinearMap) y :=
    (D y hy).hasFDerivAt.sub J.toContinuousLinearMap.hasFDerivAt
  have M := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f:=g) (fun y Y=>(gD y Y).differentiableAt)
    (fun y Y=>by rw [(gD y Y).fderiv]; exact E y Y) (convex_ball x r) hb ha
  have H : F a-F b-J (a-b)=g a-g b := by
    unfold g
    rw [map_sub]
    abel
  rwa [←H] at M

theorem actualGraph_same_tilted_family_has_one_stationary_inverse_window
    (F : ℕ→SpaceModel→SpaceModel) (G : SpaceModel→SpaceModel) (x : SpaceModel) (r : ℝ)
    (r₀ : 0<r) (J : SpaceModel≃L[ℝ]SpaceModel) (c : ℝ≥0)
    (small : c<‖J.symm.toContinuousLinearMap‖₊⁻¹)
    (g : ApproximatesLinearOn G J.toContinuousLinearMap (ball x (2*r)) c)
    (f : ∀ᶠ n in atTop,ApproximatesLinearOn (F n) J.toContinuousLinearMap (ball x (2*r)) c)
    (center : Tendsto (fun n=>F n x) atTop (𝓝 (G x))) :
    let k := (‖J.symm.toContinuousLinearMap‖₊⁻¹-c : ℝ≥0)
    ∃ R>0,∃ I : OpenPartialHomeomorph SpaceModel SpaceModel,
      I.source=ball x (2*r) ∧ (∀ z,I z=G z) ∧ ball (G x) R⊆I.target ∧
      ∀ᶠ n in atTop,∃ I' : OpenPartialHomeomorph SpaceModel SpaceModel,
        I'.source=ball x (2*r) ∧ (∀ z,I' z=F n z) ∧ ball (G x) R⊆I'.target ∧
        ∀ y∈ball (G x) R,dist (I'.symm y) (I.symm y)≤(k⁻¹:ℝ≥0)*dist y (F n (I.symm y)) := by
  intro k
  let S := ball x (2*r)
  let s : Subsingleton SpaceModel ∨ c<‖J.symm.toContinuousLinearMap‖₊⁻¹ := Or.inr small
  let R := (k:ℝ)*r/3
  have k₀ : 0<k := tsub_pos_of_lt small
  have kR : 0<(k:ℝ)*r := mul_pos (NNReal.coe_pos.mpr k₀) r₀
  have R₀ : 0<R := div_pos kR (by norm_num)
  have rs : closedBall x r⊆S := closedBall_subset_ball (by linarith only [r₀])
  let I := g.toOpenPartialHomeomorph G S s isOpen_ball
  have Gi : closedBall (G x) ((k:ℝ)*r)⊆I.target := by
    have H := g.closedBall_subset_target s isOpen_ball r₀.le rs
    simpa only [k,NNReal.coe_sub small.le,NNReal.coe_inv] using H
  have G' : ball (G x) R⊆I.target := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by unfold R;linarith only [kR]))).trans Gi
  refine ⟨R,R₀,I,rfl,fun _=>rfl,G',?_⟩
  filter_upwards [f,center.eventually (ball_mem_nhds _ R₀)] with n h nC
  let I' := h.toOpenPartialHomeomorph (F n) S s isOpen_ball
  have Fi : closedBall (F n x) ((k:ℝ)*r)⊆I'.target := by
    have B := h.closedBall_subset_target s isOpen_ball r₀.le rs
    simpa only [k,NNReal.coe_sub small.le,NNReal.coe_inv] using B
  have F' : ball (G x) R⊆I'.target := by
    intro y Y
    have T := dist_triangle y (G x) (F n x)
    have D := mem_ball.mp Y
    have C := mem_ball.mp nC
    rw [dist_comm (F n x) (G x)] at C
    exact Fi (mem_closedBall.mpr (by unfold R at D C; linarith only [T,D,C,kR]))
  refine ⟨I',rfl,fun _=>rfl,F',?_⟩
  intro y Y
  have V : I'.symm y∈S := I'.map_target (F' Y)
  have W : I.symm y∈S := I.map_target (G' Y)
  have A := (h.antilipschitz s).le_mul_dist (⟨I'.symm y,V⟩:S) (⟨I.symm y,W⟩:S)
  change dist (I'.symm y) (I.symm y)≤(k⁻¹:ℝ≥0)*dist (F n (I'.symm y)) (F n (I.symm y)) at A
  have eq : F n (I'.symm y)=y := I'.right_inv (F' Y)
  rwa [eq] at A

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_stationary_projection_approximates_its_same_linear_block
#print axioms EMClassification.Tod4.actualGraph_same_tilted_family_has_one_stationary_inverse_window