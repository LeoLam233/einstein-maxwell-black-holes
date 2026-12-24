import TOD4_SCHAUDER_ACTUAL_SCALED_DRIFT_COST_R3

/-! True first-order coefficients enter the relative-radius
interior estimate of the closed elliptic inverse. The
interpolation scale is chosen before the graph/source bounds. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1800000 in
theorem actualGraph_common_relative_center_with_real_drift
    (α ℓ B D δ : ℝ) (α₀ : 0<α) (α₁ : α<1) (ℓ₀ : 0<ℓ)
    (B₀ : 0≤B) (D₀ : 0≤D) (δ₀ : 0<δ) :
    ∃ ε>0,∃ C≥0,∀ (z : SpaceModel) (d : ℝ),0<d→d≤1→
      ∀ (u f : SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ)
      (U S K : ℝ),0≤U→0≤S→0≤K→
      ContDiffOn ℝ 2 u (ball z (d/2)) →
      (∀ x∈ball z (d/2),|u x|≤U) →
      (∀ x∈ball z (d/2),∀ i j,|graphCoreHessian u x i j|≤K) →
      ActualGraphLocalScalarHolderBound (ball z (d/2)) α S f →
      (∀ j,ActualGraphLocalScalarHolderBound (ball z (d/2)) α D (b j)) →
      (∀ i j,ActualGraphLocalScalarHolderBound (ball z (d/2)) α B (fun x=>A x i j)) →
      (∀ x∈ball z (d/2),∀ i j,A x i j=A x j i) →
      (∀ v : SpaceModel,ℓ*‖v‖^2≤spinPhysicalQuadratic (A z) (fun i=>v i)) →
      (∀ x∈ball z (d/2),actualNewtonMatrixContraction A (graphCoreHessian u) x=
        actualGraphDriftCorrectedLoad f b u x) →
      ∀ i j,(ε*d)^2*|graphCoreHessian u z i j|≤C*(U+S)+δ*(ε*d)^2*K := by
  obtain ⟨e,e₀,C,C₀,center⟩ :=
    actualGraph_common_relative_center_retains_scaled_source α ℓ B (δ/2) α₀ α₁ ℓ₀ B₀ (half_pos δ₀)
  obtain ⟨t,t₀,t₁,tp⟩ := actualGraph_choose_one_interpolation_t α (36*C*D) (δ/2)
    α₁ (by positivity) (half_pos δ₀)
  let τ := t/2
  have τ₀ : 0<τ := half_pos t₀
  have τ₁ : τ≤1/4 := by dsimp [τ]; linarith only [t₁]
  have tp' : 36*C*D*τ^(1-α)≤δ/2 := by
    have e := Real.rpow_le_rpow τ₀.le (half_le_self t₀.le) (sub_nonneg.mpr α₁.le)
    exact (mul_le_mul_of_nonneg_left e (by positivity)).trans tp
  let P := 24*e^2*D/(τ*τ^α)
  have P₀ : 0≤P := by dsimp [P]; positivity
  let C' := C*(1+e^2+P)
  refine ⟨e/2,half_pos e₀,C',by dsimp [C']; positivity,?_⟩
  intro z d d₀ d₁ u f A b U S K U₀ S₀ K₀ uC uB uK fS bD aB sym pos law i j
  let h := d/2
  let r := e*h
  let s := τ*h
  let V := 4*(U/(s*s^α))+6*(K*s^(1-α))
  have h₀ : 0<h := half_pos d₀
  have h₁ : h≤1 := by dsimp [h]; linarith only [d₁]
  have s₀ : 0<s := mul_pos τ₀ h₀
  have s₁ : s≤1 := ((mul_le_mul_of_nonneg_right τ₁ h₀.le).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num))).trans (by norm_num)
  have sub : ball z (h/2)⊆ball z h := ball_subset_ball (half_le_self h₀.le)
  have shift : h/2+s<h := by
    have k := mul_le_mul_of_nonneg_right τ₁ h₀.le
    dsimp only [s]
    linarith only [k,h₀]
  have V₀ : 0≤V := by dsimp [V]; positivity
  have hV (j : Ix3) : ActualGraphLocalScalarHolderBound (ball z (h/2)) α V
      (graphDir (endUnitAxis j) u) :=
    actualGraph_local_Holder_mono_domain _ _ ball_subset_closedBall α V _
      (actualGraph_classical_slope_full_holder_from_original_sup z (h/2) h s α U K s₀
        s₁ shift α₀ α₁.le U₀ K₀ u uC uB uK j)
  have F := actualGraph_actual_drift_source_Holder (ball z (h/2)) α S D V D₀ V₀ f b u
    (actualGraph_local_Holder_mono_domain _ _ sub _ _ _ fS)
    (fun j=>actualGraph_local_Holder_mono_domain _ _ sub _ _ _ (bD j)) hV
  have Q := center z h h₀ h₁ u (actualGraphDriftCorrectedLoad f b u) A U (S+6*D*V) K
    U₀ (by positivity) K₀ (uC.mono sub) (fun x hx=>uB x (sub hx)) (fun x hx=>uK x (sub hx)) F
    (fun a b=>actualGraph_local_Holder_mono_domain _ _ sub _ _ _ (aB a b))
    (fun x hx=>sym x (sub hx)) pos (fun x hx=>law x (sub hx)) i j
  have T := actualGraph_true_scaled_drift_interpolation_cost α τ h e U K α₁ τ₀ h₀ h₁ U₀ K₀
  change r^2*V≤e^2*(4*U/(τ*τ^α))+6*(r^2*K)*τ^(1-α) at T
  have T' := mul_le_mul_of_nonneg_left T (show 0≤6*C*D by positivity)
  have a : r^2≤e^2 := by
    dsimp only [r]
    exact pow_le_pow_left₀ (mul_nonneg e₀.le h₀.le) (mul_le_of_le_one_right e₀.le h₁) _
  have bS := mul_le_mul_of_nonneg_right a (mul_nonneg C₀ S₀)
  have η := mul_le_mul_of_nonneg_right tp' (mul_nonneg (sq_nonneg r) K₀)
  have m : C*(U+P*U+e^2*S)≤C'*(U+S) := by
    unfold C'
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ C₀
    nlinarith only [mul_nonneg P₀ S₀,mul_nonneg (sq_nonneg e) U₀,S₀]
  have drift : 6*C*D*(r^2*V)≤C*(P*U)+(δ/2)*(r^2*K) := by
    calc
      _ ≤ 6*C*D*(e^2*(4*U/(τ*τ^α))+6*(r^2*K)*τ^(1-α)) := T'
      _ = C*(P*U)+(36*C*D*τ^(1-α))*(r^2*K) := by dsimp only [P]; ring
      _ ≤ _ := add_le_add_right η _
  have eS : C*(r^2*S)≤C*(e^2*S) := by nlinarith only [bS]
  have E : (e/2)*d=r := by dsimp [r,h]; ring
  rw [E]
  calc
    _ ≤ C*(U+r^2*(S+6*D*V))+(δ/2)*r^2*K := Q
    _ = C*U+C*(r^2*S)+6*C*D*(r^2*V)+(δ/2)*(r^2*K) := by ring
    _ ≤ C*U+C*(e^2*S)+(C*(P*U)+(δ/2)*(r^2*K))+(δ/2)*(r^2*K) :=
      add_le_add_left (add_le_add (add_le_add_right eS _) drift) _
    _ = C*(U+P*U+e^2*S)+δ*r^2*K := by ring
    _ ≤ _ := add_le_add_left m _

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_common_relative_center_with_real_drift
