import integration_tod3.RestActualSubcriticalExteriorC1
import integration_tod3.RestNewtonActualSameFieldRates

namespace EMClassification.Tod3.RestNewton
open Set Filter Metric MeasureTheory Tod4
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section
set_option autoImplicit false

/-! All stages use compact filling only as a device for Newton.
The real function outside the cutoff and its actual derivatives
are re-read before every iteration. -/
theorem rest_actual_outer_fill_packages_same_jet_and_source
    (w : SpaceModel→ℝ) (S b t B T : ℝ) (b0 : 0<b) (t0 : 0≤t) (B0 : 0≤B)
    (wS : ContDiffOn ℝ ∞ w {y|S<‖y‖}) (w0 : RestActualExteriorFirstJetRate w b)
    (hΔ : ∀ x : SpaceModel,T<‖x‖→|graphCoreLaplacian w x|≤B*‖x‖^(-t)) :
    ∃ R>0,∃ A≥0,actualRestInitialJets (restOuterFilledTail R w) b A ∧
      ∃ D≥0,∀ x,|graphCoreLaplacian (restOuterFilledTail R w) x|≤D*(1+‖x‖)^(-t) := by
  let R := max (max S T) 1+1
  have SR : S<R := by
    unfold R
    have T1 : S≤max (max S T) 1 := (le_max_left _ _).trans (le_max_left _ _)
    linarith only [T1]
  have R1 : 1≤R := by
    unfold R
    have F := le_max_right (max S T) (1:ℝ)
    linarith only [F]
  have R0 : 0<R := zero_lt_one.trans_le R1
  have TR : T≤2*R := by
    have B : T≤max (max S T) 1 := (le_max_right _ _).trans (le_max_left _ _)
    unfold R at R1 ⊢
    linarith only [B,R1]
  have hf := rest_actual_outer_filled_tail_smooth S R R0 SR w wS
  obtain ⟨A,A0,I⟩ := rest_actual_global_smooth_with_exterior_C1_defines_initial_jet _ b b0 hf
    (rest_actual_filled_tail_has_same_exterior_first_rate R R0 w b w0)
  refine ⟨R,R0,A,A0,I,?_⟩
  exact rest_actual_outer_filled_Laplacian_source_same_decay w S R t B R1 SR t0 B0 wS
    (fun x hx=>hΔ x (TR.trans_lt hx))

theorem rest_actual_original_exterior_subcritical_Newton_improves
    (w : SpaceModel→ℝ) (S b p B T : ℝ) (b0 : 0<b) (p0 : 0<p) (p1 : p<1) (B0 : 0≤B)
    (wS : ContDiffOn ℝ ∞ w {y|S<‖y‖}) (w0 : RestActualExteriorFirstJetRate w b)
    (hΔ : ∀ x : SpaceModel,T<‖x‖→|graphCoreLaplacian w x|≤B*‖x‖^(-2-p)) :
    RestActualExteriorFirstJetRate w p := by
  obtain ⟨R,R0,A,_A0,I,D,D0,H⟩ := rest_actual_outer_fill_packages_same_jet_and_source w S b
    (2+p) B T b0 (by linarith only [p0]) B0 wS w0 (by
      rw [show -(2+p)= -2-p by ring]
      exact hΔ)
  apply rest_actual_original_recovers_filled_exterior_first_rate R R0
  exact rest_actual_subcritical_Newton_returns_exterior_C1 _ b A p D I p0 p1 D0 (by
    unfold actualRestShortSourceDecay
    rw [show -2-p= -(2+p) by ring]
    exact H)

theorem rest_actual_original_exterior_supercritical_Newton_crosses
    (w : SpaceModel→ℝ) (S b t B T : ℝ) (b0 : 0<b) (t3 : 3<t) (t4 : t<4) (B0 : 0≤B)
    (wS : ContDiffOn ℝ ∞ w {y|S<‖y‖}) (w0 : RestActualExteriorFirstJetRate w b)
    (hΔ : ∀ x : SpaceModel,T<‖x‖→|graphCoreLaplacian w x|≤B*‖x‖^(-t)) :
    RestActualExteriorFirstJetRate w 1 := by
  obtain ⟨R,R0,A,_A0,I,D,D0,H⟩ := rest_actual_outer_fill_packages_same_jet_and_source w S b
    t B T b0 (by linarith only [t3]) B0 wS w0 hΔ
  obtain ⟨M,_M0,J⟩ := actual_rest_same_field_crosses_to_unit_first_jet _ b A t D I t3 t4 D0 H
  exact rest_actual_original_recovers_filled_exterior_first_rate R R0 w 1
    (rest_actual_initial_global_Jet_reads_exterior _ 1 M J)

theorem rest_actual_original_critical_receives_same_log_monopole
    (w : SpaceModel→ℝ) (S B T : ℝ) (B0 : 0≤B)
    (wS : ContDiffOn ℝ ∞ w {y|S<‖y‖}) (w0 : RestActualExteriorFirstJetRate w 1)
    (hΔ : ∀ x : SpaceModel,T<‖x‖→|graphCoreLaplacian w x|≤B*‖x‖^(-4:ℝ)) :
    ∃ R>0,∃ A≥0,∃ D≥0,actualRestInitialJets (restOuterFilledTail R w) 1 A ∧
      actualRestCriticalSourceBound (graphCoreLaplacian (restOuterFilledTail R w)) D ∧
      ∀ x : SpaceModel,max (2*R) 2<‖x‖→
        let μ := actualRestCriticalCoefficient (restOuterFilledTail R w)
        let J := (volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*Real.log (‖x‖/2)
        |w x-μ*‖x‖⁻¹|≤graphNewtonScale*actualRestCriticalRemainderPrice D ‖x‖ ∧
        ∀ i : Ix3,|graphDir (endUnitAxis i) w x+μ*‖x‖^(-3:ℝ)*x i|≤
          actualRestWeightedCenteredPrice 2 4 graphNewtonScale (32*graphNewtonScale) D ‖x‖ J := by
  obtain ⟨R,R0,A,A0,I,D,D0,H⟩ := rest_actual_outer_fill_packages_same_jet_and_source w S 1
    4 B T zero_lt_one (by norm_num) B0 wS w0 hΔ
  let F := restOuterFilledTail R w
  have fm : Measurable (graphCoreLaplacian F) := by
    unfold graphCoreLaplacian
    simp only [Fin.sum_univ_three]
    have smooth := I.2.2.1
    exact (((graphCoreHessian_smooth F smooth 0 0).continuous.measurable.add
      (graphCoreHessian_smooth F smooth 1 1).continuous.measurable).add
      (graphCoreHessian_smooth F smooth 2 2).continuous.measurable)
  have Bnd : actualRestCriticalSourceBound (graphCoreLaplacian F) D := by
    refine ⟨D0,fm,fun y=>?_⟩
    have q := H y
    rw [show (-4:ℝ)= -(↑(4:ℕ):ℝ) by norm_num,Real.rpow_neg (by positivity : 0≤(1+‖y‖:ℝ)),
      Real.rpow_natCast,←div_eq_mul_inv] at q
    exact q
  refine ⟨R,R0,A,A0,D,D0,I,Bnd,?_⟩
  intro x hx
  have X := actual_rest_same_field_critical_mass_and_gradient F 1 A D I Bnd x
    ((le_max_right _ _).trans_lt hx).le
  obtain ⟨E,G⟩ := rest_actual_filled_tail_same_zeroth_first R R0 w x ((le_max_left _ _).trans_lt hx)
  have H0 : F x=w x := E
  have H1 (i : Ix3) : graphDir (endUnitAxis i) F x=graphDir (endUnitAxis i) w x := G i
  dsimp only at X
  simp_rw [H0,H1] at X
  exact X

#print axioms rest_actual_outer_fill_packages_same_jet_and_source
#print axioms rest_actual_original_exterior_subcritical_Newton_improves
#print axioms rest_actual_original_exterior_supercritical_Newton_crosses
#print axioms rest_actual_original_critical_receives_same_log_monopole
end
end EMClassification.Tod3.RestNewton