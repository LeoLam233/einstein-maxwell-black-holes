import integration_tod3.RestActualExteriorJetCutBridge
import integration_tod3.RestNewtonActualSupercriticalGradient

/-! C30R L4518–23, same actual cap-free spatial height, with no
assertion about a physical equation in the artificial filled core.
The t=10/3 source gives the same mu at orders zero and one. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

theorem actual_outer_supercritical_height_centered_power
    (q A B C : ℝ) (q₃ : q<3) (A₀ : 0≤A) (B₀ : 0≤B) (C₀ : 0≤C) :
    ∃ K≥0,∀ r≥2,
      let J := (volume : Measure SpaceModel).real (closedBall 0 1)+
        4*Real.pi*(r/2)^(4-(10/3:ℝ))/(4-(10/3:ℝ))
      actualRestWeightedCenteredPrice q (10/3) A B C r J≤K*r^(-q-1/3) := by
  let t : ℝ := 10/3
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  let J₀ := 4*Real.pi/(4-t)/(2:ℝ)^(4-t)
  let K₂ := (A*C)*(4*Real.pi/(3-q))/((2:ℝ)^(-t)*(2:ℝ)^(3-q))
  let K₃ := A*C*(((2:ℝ)^(-q))⁻¹+1)*(4*Real.pi/(t-3))/(2:ℝ)^(3-t)
  let K := B*C*V+B*C*J₀+K₂+K₃
  have V₀ : 0≤V := ENNReal.toReal_nonneg
  have K₀ : 0≤K := by
    have T : 0<4-t := by norm_num [t]
    have T' : 0<t-3 := by norm_num [t]
    have Q : 0<3-q := sub_pos.mpr q₃
    unfold K J₀ K₂ K₃
    positivity
  refine ⟨K,K₀,fun r hr=>?_⟩
  let J := V+4*Real.pi*(r/2)^(4-t)/(4-t)
  have r₀ : 0<r := by linarith only [hr]
  have r₁ : 1≤r := by linarith only [hr]
  have half (a : ℝ) : (r/2)^a=r^a/(2:ℝ)^a :=
    Real.div_rpow r₀.le (by norm_num : (0:ℝ)≤2) a
  have merge (a b : ℝ) : r^a*r^b=r^(a+b) := (Real.rpow_add r₀ _ _).symm
  have Jread : J=V+J₀*r^(4-t) := by
    unfold J J₀
    rw [half]
    ring
  let α := -q-1/3
  have a₁ : (-q-1)+(4-t)=α := by unfold α t; ring
  have a₂ : (-t)+(3-q)=α := by unfold α t; ring
  have a₃ : (-q)+(3-t)=α := by unfold α t; ring
  have L₁ : (B*C*r^(-q-1))*J=
      B*C*V*r^(-q-1)+B*C*J₀*r^α := by
    rw [Jread]
    calc
      _=B*C*V*r^(-q-1)+B*C*J₀*(r^(-q-1)*r^(4-t)) := by ring
      _=_ := by rw [merge,a₁]
  have L₂ : (A*C*(r/2)^(-t))*(4*Real.pi*((r/2)^(3-q)/(3-q)))=K₂*r^α := by
    rw [half,half]
    unfold K₂
    calc
      _=(A*C*(4*Real.pi/(3-q))/((2:ℝ)^(-t)*(2:ℝ)^(3-q)))*(r^(-t)*r^(3-q)) := by ring
      _=_ := by rw [merge,a₂]
  have L₃ : (A*((r/2)^(-q)+r^(-q))*C)*(4*Real.pi*(r/2)^(3-t)/(t-3))=K₃*r^α := by
    rw [half,half]
    unfold K₃
    calc
      _=(A*C*(((2:ℝ)^(-q))⁻¹+1)*(4*Real.pi/(t-3))/(2:ℝ)^(3-t))*(r^(-q)*r^(3-t)) := by ring
      _=_ := by rw [merge,a₃]
  change actualRestWeightedCenteredPrice q t A B C r J≤K*r^α
  unfold actualRestWeightedCenteredPrice
  rw [L₁,L₂,L₃]
  have H : r^(-q-1)≤r^α := Real.rpow_le_rpow_of_exponent_le r₁ (by unfold α; linarith)
  have P := mul_le_mul_of_nonneg_left H (by positivity : 0≤B*C*V)
  unfold K
  linarith only [P]

theorem actual_outer_height_same_filled_Newton_first_jet
    (v : SpaceModel→ℝ) (S R B : ℝ) (R₁ : 1≤R) (S_R : S<R) (B₀ : 0≤B)
    (vS : ContDiffOn ℝ ∞ v {x : SpaceModel|S<‖x‖})
    (vJ : RestActualExteriorFirstJetRate v (1/2:ℝ))
    (src : ∀ x : SpaceModel,2*R<‖x‖→|graphCoreLaplacian v x|≤B*‖x‖^(-(10/3:ℝ))) :
    let μ := actualRestCriticalCoefficient (restOuterFilledTail R v)
    ∃ K≥0,∀ x,2*R<‖x‖→
      |v x-μ*‖x‖⁻¹|≤K*‖x‖^(-(4/3:ℝ)) ∧
      ∀ i : Ix3,|graphDir (endUnitAxis i) v x+μ*‖x‖^(-3:ℝ)*x i|≤K*‖x‖^(-(7/3:ℝ)) := by
  intro μ
  let W := restOuterFilledTail R v
  have R₀ : 0<R := zero_lt_one.trans_le R₁
  have sm : ContDiff ℝ ∞ W := rest_actual_outer_filled_tail_smooth S R R₀ S_R v vS
  obtain ⟨C,_C₀,init⟩ := rest_actual_global_smooth_with_exterior_C1_defines_initial_jet W (1/2)
    (by norm_num) sm (rest_actual_filled_tail_has_same_exterior_first_rate R R₀ v _ vJ)
  obtain ⟨A,A₀,srcW⟩ := rest_actual_outer_filled_Laplacian_source_same_decay v S R (10/3)
    B R₁ S_R (by norm_num) B₀ vS src
  have a₀ : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  obtain ⟨K₁,K₁p,k₁⟩ := actual_outer_supercritical_height_centered_power 1 graphNewtonScale
    (2*graphNewtonScale) A (by norm_num) a₀ (by positivity) A₀
  obtain ⟨K₂,K₂p,k₂⟩ := actual_outer_supercritical_height_centered_power 2 graphNewtonScale
    (32*graphNewtonScale) A (by norm_num) a₀ (by positivity) A₀
  refine ⟨max K₁ K₂,K₁p.trans (le_max_left _ _),fun x hx=>?_⟩
  have r₂ : 2≤‖x‖ := by linarith only [R₁,hx]
  obtain ⟨P,Q⟩ := actual_rest_same_field_supercritical_first_jet W (1/2) C (10/3) A
    init (by norm_num) (by norm_num) A₀ srcW x r₂
  obtain ⟨read,dread⟩ := rest_actual_filled_tail_same_zeroth_first R R₀ v x hx
  change W x=v x at read
  change ∀ i : Ix3,graphDir (endUnitAxis i) W x=graphDir (endUnitAxis i) v x at dread
  rw [read] at P
  simp_rw [dread] at Q
  have k1 := k₁ ‖x‖ r₂
  have k2 := k₂ ‖x‖ r₂
  dsimp only at k1 k2
  rw [show (-1-1/3:ℝ)= -(4/3) by norm_num] at k1
  rw [show (-2-1/3:ℝ)= -(7/3) by norm_num] at k2
  exact ⟨P.trans (k1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))),
    fun i=>(Q i).trans (k2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)))⟩

#print axioms actual_outer_supercritical_height_centered_power
#print axioms actual_outer_height_same_filled_Newton_first_jet
end
end EMClassification.Tod3.RestNewton