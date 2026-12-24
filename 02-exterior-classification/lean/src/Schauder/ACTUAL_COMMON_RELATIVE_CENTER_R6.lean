import TOD4_SCHAUDER_ACTUAL_ALL_CENTERS_COEFFICIENT_R3
import TOD4_SCHAUDER_ACTUAL_PHYSICAL_POINT_ABSORPTION_R5

/-! Exact center estimates from a single fixed relative scale and
one choice of cutoff, uniform over all centers and all truly C²
members satisfying the same principal and source prices. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 2100000 in
theorem actualGraph_common_relative_center_estimates
    (α ℓ B δ : ℝ) (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ)
    (B₀ : 0≤B) (δ₀ : 0<δ) :
    ∃ ε>0,∃ C≥0,∀ (z : SpaceModel) (d : ℝ),0<d→d≤1→
      ∀ (u f : SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
      (U S H : ℝ),0≤U→0≤S→0≤H→
      ContDiffOn ℝ 2 u (ball z (d/2)) →
      (∀ x∈ball z (d/2),|u x|≤U) →
      (∀ x∈ball z (d/2),∀ i j,|graphCoreHessian u x i j|≤H) →
      ActualGraphLocalScalarHolderBound (ball z (d/2)) α S f →
      (∀ i j,ActualGraphLocalScalarHolderBound (ball z (d/2)) α B (fun x=>A x i j)) →
      (∀ x∈ball z (d/2),∀ i j,A x i j=A x j i) →
      (∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (A z) (fun i=>v i)) →
      (∀ x∈ball z (d/2),actualNewtonMatrixContraction A (graphCoreHessian u) x=f x) →
      ∀ i j,(ε*d)^2*|graphCoreHessian u z i j|≤ C*(U+S)+δ*(ε*d)^2*H := by
  let ML := Real.sqrt B
  let MK := Real.sqrt (1/ℓ)
  let N := 9*ML
  let B' := 9*MK^2*B*(1+N^α)
  have ML₀ : 0≤ML := Real.sqrt_nonneg _
  have MK₀ : 0≤MK := Real.sqrt_nonneg _
  have N₀ : 0≤N := by dsimp [N]; positivity
  have B'₀ : 0≤B' := by dsimp [B']; positivity
  obtain ⟨D,D₀,C,C₀,χ,χs,⟨K,K₀,χH⟩,center⟩ :=
    actualGraph_same_physical_center_absorbs_original_Hessian α B' ML MK δ α₀ α₁ B'₀ ML₀ MK₀ δ₀
  let V := 9*MK^2*B*N^α
  let E := K*(V*2^α)+K*V+K*(V*2^α)
  have E₀ : 0≤E := by dsimp [E,V]; positivity
  obtain ⟨ε,ε₀,radius⟩ := actualGraph_choose_one_uniform_relative_scale α D E (3*N/2)
    α₀ D₀ E₀ (by positivity)
  let C' := C*(1+N^α)
  have C'₀ : 0≤C' := by dsimp [C']; positivity
  refine ⟨ε,ε₀,C',C'₀,?_⟩
  intro z d d₀ d₁ u f A U S H U₀ S₀ H₀ uc uh HH fH AH sym pos eq i j
  let r := ε*d
  let O : Opens SpaceModel := ⟨ball z (d/2),isOpen_ball⟩
  obtain ⟨r₀,r₁,space,ep,eqp⟩ := radius d d₀ d₁
  change 0<r at r₀
  change r≤1 at r₁
  change 2*r*(3*N/2)<d/2 at space
  have zO : z∈O := mem_ball_self (half_pos d₀)
  let M := actualSpinCoframe (A z)
  let P := M⁻¹
  have PD (q : Tangent) (hq : q≠0) : 0<spinPhysicalQuadratic (A z) q := by
    let v : SpaceModel := WithLp.toLp 2 q
    have nz : v≠0 := fun h=>hq (congrArg WithLp.ofLp h)
    exact (mul_pos ℓ₀ (sq_pos_of_pos (norm_pos_iff.mpr nz))).trans_le (pos v)
  obtain ⟨lk,kl,normalized⟩ := actualGraph_positive_cholesky_normalized_frame (A z) (sym z zO) PD
  let L := (actualGraphMatrixCoordinateEquiv M.transpose P.transpose lk kl).toContinuousLinearMap
  have read (i j : Ix3) : L (endUnitAxis j) i=M.transpose i j :=
    actualGraph_matrixCoordinateEquiv_axis M.transpose P.transpose lk kl i j
  have diag (i : Ix3) : A z i i≤B := (le_abs_self _).trans ((AH i i).1 z zO)
  obtain ⟨sL,sP⟩ := actualGraph_uniform_physical_cholesky_prices (A z) ℓ B ℓ₀ B₀
    (sym z zO) diag pos
  have bL (i j : Ix3) : |L (endUnitAxis j) i|≤ML := by rw [read]; exact sL i j
  have bP (i j : Ix3) : |P i j|≤MK := sP i j
  have lp : ‖L‖≤N := actualGraph_matrix_coordinate_operator_price L ML ML₀ bL
  have pk : (show Matrix Ix3 Ix3 ℝ from fun i j=>L (endUnitAxis j) i)*P.transpose=1 := by
    have e : (show Matrix Ix3 Ix3 ℝ from fun i j=>L (endUnitAxis j) i)=M.transpose := by
      ext i j
      exact read i j
    rw [e]
    exact lk
  have space' : 3*r*N<d/2 := by linarith only [space]
  have fit : MapsTo (fun y=>z+r • L y) (ball (0:SpaceModel) 3) O :=
    actualGraph_normalized_frame_fit_in_true_ball L z r N (d/2) r₀ lp space'
  have fit₂ : MapsTo (fun y=>z+r • L y) (ball (0:SpaceModel) 2) O :=
    fun _ hy=>fit (ball_subset_ball (by norm_num) hy)
  have ao : ∀ i j,ActualGraphLocalScalarHolderBound (ball (0:SpaceModel) 2) α B'
      (fun y=>actualGraphNormalizedCoefficient A P L z r y i j) :=
    actualGraph_every_scaled_frame_retains_one_coefficient_budget A z O α B MK N α₀.le B₀ MK₀ N₀
      r r₀ r₁ P bP L lp fit₂ AH
  have AH' : ∀ x∈closedBall z (d/3),∀ y∈closedBall z (d/3),∀ i j,
      |A x i j-A y i j|≤B*‖x-y‖^α := by
    have s : closedBall z (d/3)⊆ball z (d/2) := closedBall_subset_ball (by linarith only [d₀])
    exact fun x hx y hy i j=>(AH i j).2 x (s hx) y (s hy)
  have space₂ : 2*r*N≤d/3 := by linarith only [space',d₀]
  have bb := actualGraph_normalized_cutoff_coefficient_on_any_paid_radius A P L z χ
    α (d/3) r MK B K K N α₀.le r₀ MK₀ B₀ K₀ K₀ lp space₂ bP normalized AH' χs χH.1 χH.2
  change 0≤E*r^α ∧ actualNewtonHolderMatrixBound α (E*r^α)
    (actualGraphCutSchauderB χ (actualGraphNormalizedCoefficient A P L z r)) at bb
  have h := center u f A O z r U H S (E*r^α) r₀ U₀ H₀ S₀ bb.1 ep eqp
    L P pk bL (fun i j=>bP j i) fit uc uh HH fH sym eq ao bb.2 i j
  have rs : r*‖L‖≤N := (mul_le_of_le_one_left (norm_nonneg _) r₁).trans lp
  have Np : 0≤N^α := Real.rpow_nonneg N₀ _
  have mk : 1+(r*‖L‖)^α≤1+N^α := add_le_add_right
    (Real.rpow_le_rpow (mul_nonneg r₀.le (norm_nonneg _)) rs α₀.le) _
  have rB : r^2≤1 := (pow_le_pow_left₀ r₀.le r₁ 2).trans_eq (one_pow _)
  have bounds : U+r^2*(S*(1+(r*‖L‖)^α))≤(1+N^α)*(U+S) := by
    calc
      _ ≤ U+1*(S*(1+N^α)) := add_le_add_right
        (mul_le_mul rB (mul_le_mul_of_nonneg_left mk S₀) (by positivity) (by norm_num)) _
      _ ≤ _ := by nlinarith only [mul_nonneg U₀ Np]
  calc
    _ ≤ C*(U+r^2*(S*(1+(r*‖L‖)^α)))+δ*r^2*H := h
    _ ≤ C*((1+N^α)*(U+S))+δ*r^2*H :=
      add_le_add_left (mul_le_mul_of_nonneg_left bounds C₀) _
    _ = _ := by dsimp only [C',r]; ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_common_relative_center_estimates
