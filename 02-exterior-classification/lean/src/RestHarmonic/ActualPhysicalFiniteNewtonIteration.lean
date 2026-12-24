import integration_tod3.RestActualFarLaplacianDoubles
import integration_tod3.RestActualExteriorNewtonBridge
import integration_tod3.RestNewtonFiniteDyadicIteration

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 RestNewton
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_actual_finite_exterior_C1_has_common_rate
    {I : Type*} [Fintype I] (w : I→SpaceModel→ℝ) (b : ℝ)
    (h : ∀ i,RestActualExteriorFirstJetRate (w i) b) :
    ∃ R A,0≤A ∧
      (∀ x : SpaceModel,R<‖x‖→∀ i,|w i x|≤A*‖x‖^(-b)) ∧
      (∀ x : SpaceModel,R<‖x‖→∀ i a,|graphDir (endUnitAxis a) (w i) x|≤A*‖x‖^(-b-1)) := by
  classical
  unfold RestActualExteriorFirstJetRate at h
  choose R A A0 U D using h
  let P := ∑ i,|R i|
  let K := ∑ i,A i
  have K0 : 0≤K := Finset.sum_nonneg (fun i _=>A0 i)
  have Q (i : I) : R i≤P := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _=>abs_nonneg (R j)) (Finset.mem_univ i))
  have W (i : I) : A i≤K := Finset.single_le_sum (fun j _=>A0 j) (Finset.mem_univ i)
  refine ⟨P,K,K0,?_,?_⟩
  · intro x hx i
    exact (U i x ((Q i).trans_lt hx)).trans
      (mul_le_mul_of_nonneg_right (W i) (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx i a
    exact (D i x ((Q i).trans_lt hx) a).trans
      (mul_le_mul_of_nonneg_right (W i) (Real.rpow_nonneg (norm_nonneg _) _))

theorem rest_actual_doubled_source_same_all_slots
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ b S : ℝ) (b0 : 0<b)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (P : ∀ k,RestActualExteriorFirstJetRate (C.state τ k) b) :
    ∃ T,∃ D≥0,∀ x : SpaceModel,T≤‖x‖→∀ k,
      |graphCoreLaplacian (C.state τ k) x|≤D*‖x‖^(-2-2*b) := by
  obtain ⟨R,A,A0,U,G⟩ := rest_actual_finite_exterior_C1_has_common_rate (C.state τ) b P
  let Z := max S R
  exact rest_actual_far_Laplacian_doubles_same_C1 C τ b A Z b0 A0
    (fun x h=>tail x ((le_max_left _ _).trans_lt h))
    (fun x h=>U x ((le_max_right _ _).trans_lt h))
    (fun x h=>G x ((le_max_right _ _).trans_lt h))

theorem rest_actual_weak_original_C1_improves_to_unit_on_the_same_end
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ σ S : ℝ) (σ0 : 0<σ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (init : ∀ k,RestActualExteriorFirstJetRate (C.state τ k) σ) :
    ∀ k,RestActualExteriorFirstJetRate (C.state τ k) 1 := by
  let P (b : ℝ) := ∀ k,RestActualExteriorFirstJetRate (C.state τ k) b
  have sm (k : RestPhysicalComponent) : ContDiffOn ℝ ∞ (C.state τ k) {x|S<‖x‖} :=
    rest_original_stationary_state_smooth C τ k _ tail
  refine rest_existing_critical_via_finite_dyadic_improvement P σ σ0
    (fun b _ hb k=>rest_actual_exterior_rate_at_smaller_positive_exponent _ σ b hb (init k)) ?_ ?_
  · intro b b0 b1 w k
    obtain ⟨T,D,D0,hΔ⟩ := rest_actual_doubled_source_same_all_slots C τ b S b0 tail w
    exact rest_actual_original_exterior_subcritical_Newton_improves _ S b (2*b) D T b0
      (by positivity) b1 D0 (sm k) (w k) (fun x h=>hΔ x h.le k)
  · intro w k
    obtain ⟨T,D,D0,hΔ⟩ := rest_actual_doubled_source_same_all_slots C τ (2/3) S
      (by norm_num) tail w
    refine rest_actual_original_exterior_supercritical_Newton_crosses _ S (2/3) (10/3) D T
      (by norm_num) (by norm_num) (by norm_num) D0 (sm k) (w k) (fun x h=>?_ )
    simpa only [show (-2-2*(2/3):ℝ)= -(10/3:ℝ) by norm_num] using hΔ x h.le k

structure RestActualCriticalPhysicalData {V : Set SpaceTimeModel}
    (C : RestActualStationaryChart V) (τ S : ℝ) where
  radius : ℝ
  radius_pos : 0<radius
  radius_gt_original : S<radius
  initialPrice : RestPhysicalComponent→ℝ
  sourcePrice : RestPhysicalComponent→ℝ
  initial : ∀ k,actualRestInitialJets (restOuterFilledTail radius (C.state τ k)) 1 (initialPrice k)
  critical : ∀ k,actualRestCriticalSourceBound
    (graphCoreLaplacian (restOuterFilledTail radius (C.state τ k))) (sourcePrice k)

theorem rest_actual_same_stationary_initial_end_gets_critical_Laplacian
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ σ S : ℝ) (σ0 : 0<σ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (init : ∀ k,RestActualExteriorFirstJetRate (C.state τ k) σ) :
    Nonempty (RestActualCriticalPhysicalData C τ S) := by
  classical
  have U := rest_actual_weak_original_C1_improves_to_unit_on_the_same_end C τ σ S σ0 tail init
  obtain ⟨T,D,D0,L⟩ := rest_actual_doubled_source_same_all_slots C τ 1 S zero_lt_one tail U
  let R := max (max S T) 1+1
  have R1 : 1≤R := by unfold R; linarith only [le_max_right (max S T) (1:ℝ)]
  have R0 : 0<R := zero_lt_one.trans_le R1
  have SR : S<R := by
    unfold R
    have H := (le_max_left S T).trans (le_max_left (max S T) 1)
    linarith only [H]
  have TR : T≤2*R := by
    have H := (le_max_right S T).trans (le_max_left (max S T) 1)
    unfold R at R1 ⊢
    linarith only [H,R1]
  let W (k : RestPhysicalComponent) := restOuterFilledTail R (C.state τ k)
  have sm (k : RestPhysicalComponent) : ContDiffOn ℝ ∞ (C.state τ k) {x|S<‖x‖} :=
    rest_original_stationary_state_smooth C τ k _ tail
  have smW (k : RestPhysicalComponent) : ContDiff ℝ ∞ (W k) :=
    rest_actual_outer_filled_tail_smooth S R R0 SR (C.state τ k) (sm k)
  have A (k : RestPhysicalComponent) : ∃ a,actualRestInitialJets (W k) 1 a := by
    obtain ⟨a,_,I⟩ := rest_actual_global_smooth_with_exterior_C1_defines_initial_jet _ 1 zero_lt_one (smW k)
      (rest_actual_filled_tail_has_same_exterior_first_rate R R0 (C.state τ k) 1 (U k))
    exact ⟨a,I⟩
  have Q (k : RestPhysicalComponent) : ∃ b,actualRestCriticalSourceBound (graphCoreLaplacian (W k)) b := by
    obtain ⟨b,b0,H⟩ := rest_actual_outer_filled_Laplacian_source_same_decay
      (C.state τ k) S R 4 D R1 SR (by norm_num) D0 (sm k) (fun x h=>by
        simpa only [show (-2-2*(1:ℝ))= -4 by norm_num] using L x (TR.trans h.le) k)
    refine ⟨b,b0,?_,?_⟩
    · unfold graphCoreLaplacian
      simp only [Fin.sum_univ_three]
      exact (((graphCoreHessian_smooth (W k) (smW k) 0 0).continuous.measurable.add
        (graphCoreHessian_smooth (W k) (smW k) 1 1).continuous.measurable).add
        (graphCoreHessian_smooth (W k) (smW k) 2 2).continuous.measurable)
    · intro x
      have M := H x
      rw [show (-4:ℝ)= -(↑(4:ℕ):ℝ) by norm_num,Real.rpow_neg (by positivity : 0≤(1+‖x‖:ℝ)),
        Real.rpow_natCast,←div_eq_mul_inv] at M
      exact M
  choose a ha using A
  choose q hq using Q
  exact ⟨⟨R,R0,SR,a,q,ha,hq⟩⟩

#print axioms rest_actual_finite_exterior_C1_has_common_rate
#print axioms rest_actual_weak_original_C1_improves_to_unit_on_the_same_end
#print axioms rest_actual_same_stationary_initial_end_gets_critical_Laplacian
end
end EMClassification.Tod3.RestHarmonic