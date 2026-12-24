import integration_tod3.SpinActualOuterRankOneMixedHeightJet
import TOD4_GRAPH_ACTUAL_OUTER_SUPERCRITICAL_SOURCE_LOG_ABSORPTION

/-! A weaker preliminary graph Hessian already gives a genuinely
integrable growing Dirac source. Small fixed power losses allow
all original logarithms; the native conformal metric has the same
actual zeroth limit and a true axis jet of order r⁻⁷ᐟ³. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14000000

theorem actual_outer_log_power_bounded_by_any_small_power
    (n : ℕ) (e : ℝ) (e₀ : 0<e) :
    ∃ C>0,∀ r : ℝ,1≤r→(1+Real.log r)^n≤C*r^e := by
  let δ := e/((n:ℝ)+1)
  have N : 0<(n:ℝ)+1 := by positivity
  have d0 : 0<δ := div_pos e₀ N
  refine ⟨(1+δ⁻¹)^n,by positivity,?_⟩
  intro r r1
  have rp : 0<r := zero_lt_one.trans_le r1
  have L := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos rp δ)
  rw [Real.log_rpow rp] at L
  have B : 1≤r^δ := Real.one_le_rpow r1 d0.le
  have Q : Real.log r≤δ⁻¹*r^δ := by
    rw [mul_comm,←div_eq_mul_inv]
    apply (le_div_iff₀ d0).mpr
    linarith only [L]
  have G : 1+Real.log r≤(1+δ⁻¹)*r^δ := by
    rw [add_mul,one_mul]
    linarith only [B,Q]
  have S := pow_le_pow_left₀ (by linarith only [Real.log_nonneg r1] : 0≤1+Real.log r) G n
  have H : δ*(n:ℝ)≤e := by
    have Q : δ*((n:ℝ)+1)=e := by unfold δ; field_simp [N.ne']
    linarith only [Q,d0]
  have U : (r^δ)^n=r^(δ*(n:ℝ)) := by rw [←Real.rpow_natCast,←Real.rpow_mul rp.le]
  rw [mul_pow,U] at S
  refine S.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 H) ?_)
  positivity

theorem actual_outer_same_weak_hessian_pays_conformal_metric_matrix_jet
    (Λ : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ) (γ h : SpatialCov2)
    (x : SpaceModel) (r C : ℝ) (r₁ : 1≤r) (C₀ : 0≤C)
    (same : ∀ i j,(fun y=>Λ y^2*h y i j)=ᶠ[𝓝 x](fun y=>γ y i j-Λ y^2*V y i*V y j))
    (da : DifferentiableAt ℝ Λ x) (dv : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x)
    (dg : ∀ i j,DifferentiableAt ℝ (fun y=>γ y i j) x)
    (dh : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (a : |Λ x|≤C*r) (aD : ∀ k,|actualGraphAxisDerivative k Λ x|≤C*r^(1/24:ℝ))
    (v : ∀ i,|V x i|≤C*r^(-(2:ℝ)+1/24))
    (vD : ∀ i k,|actualGraphAxisDerivative k (fun y=>V y i) x|≤C*r^(-(5/2:ℝ)+1/24))
    (g : ∀ i j,|γ x i j-(1:SpinRealMatrix) i j|≤C*r^(-(2:ℝ)+1/24))
    (gD : ∀ i j k,|actualGraphAxisDerivative k (fun y=>γ y i j) x|≤C*r^(-(3:ℝ)+1/24)) :
    let hhat := nativeSpinConformalMetric h Λ
    (∀ i j,|hhat x i j-(1:SpinRealMatrix) i j|≤(C+C^4)*r^(-(11/6:ℝ))) ∧
    actualNativeMetricAxisJetCost hhat x≤3*(C+4*C^4)*r^(-(7/3:ℝ)) := by
  intro hhat
  have rp : 0<r := zero_lt_one.trans_le r₁
  let L := C*r^(1/24:ℝ)
  let Q := C*r^(-(5/2:ℝ)+1/24)
  have L₀ : 0≤L := mul_nonneg C₀ (Real.rpow_nonneg rp.le _)
  have Q₀ : 0≤Q := mul_nonneg C₀ (Real.rpow_nonneg rp.le _)
  have K (n : ℕ) : C*r^(-(n:ℝ)+1/24)=L/r^n := by
    unfold L
    rw [Real.rpow_add rp,Real.rpow_neg rp.le,Real.rpow_natCast,div_eq_mul_inv]
    ring
  have av : |Λ x|≤L*r := a.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right C₀ (Real.one_le_rpow r₁ (by norm_num : (0:ℝ)≤1/24))) rp.le)
  obtain ⟨gv,gd⟩ := actual_native_same_graph_rank_one_full_first_budget Λ V γ h x r L L Q rp L₀ L₀ Q₀ same
    da dv dg av aD (fun i=>(v i).trans_eq (K 2)) (fun i j=>vD i j)
    (fun i j=>(g i j).trans_eq (K 2)) (fun i j k=>(gD i j k).trans_eq (K 3))
  have L4 : L^4=C^4*r^(1/6:ℝ) := by
    unfold L
    have z : (r^(1/24:ℝ))^4=r^(1/6:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul rp.le]
      norm_num
    rw [mul_pow,z]
  have L3 : L^3=C^3*r^(1/8:ℝ) := by
    unfold L
    have z : (r^(1/24:ℝ))^3=r^(1/8:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul rp.le]
      norm_num
    rw [mul_pow,z]
  have BLC (n : ℕ) : L/r^n=C*r^(1/24-(n:ℝ)) := by
    rw [←K n]
    congr 2
    ring
  have B4C (n : ℕ) : L^4/r^n=C^4*r^(1/6-(n:ℝ)) := by
    rw [L4,mul_div_assoc]
    have Z : r^(1/6:ℝ)/r^n=r^(1/6-(n:ℝ)) := by
      simpa only [Real.rpow_natCast] using (Real.rpow_sub rp (1/6:ℝ) (n:ℝ)).symm
    rw [Z]
  have RJ : L^3*Q=C^4*r^(-(7/3:ℝ)) := by
    rw [L3]
    unfold Q
    calc
      _=C^4*(r^(1/8:ℝ)*r^(-(5/2:ℝ)+1/24)) := by ring
      _=_ := by rw [←Real.rpow_add rp]; norm_num
  have Cq : 0≤((C+4*C^4)*r^(-(7/3:ℝ))) := by positivity
  refine ⟨?_,?_⟩
  · intro i j
    refine (gv i j).trans ?_
    rw [add_div,BLC 2,B4C 2]
    have P : r^(1/24-(2:ℝ))≤r^(-(11/6:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le r₁ (by norm_num)
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left P C₀]
  · rw [mul_assoc]
    apply actual_native_metric_axis_cost_from_same_all_slots hhat x _ Cq
      (fun i j=>(da.pow 2).mul (dh i j))
    intro i j k
    refine (gd i j k).trans ?_
    rw [add_div, show 2 * L^4 / r^3 = 2 * (L^4/r^3) by ring, BLC 3,B4C 3, show 2 * L^3 * Q = 2 * (L^3 * Q) by ring,RJ]
    have U : r^(1/24-(3:ℝ))≤r^(-(7/3:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le r₁ (by norm_num)
    have V' : r^(1/6-(3:ℝ))≤r^(-(7/3:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le r₁ (by norm_num)
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left U C₀,
      mul_le_mul_of_nonneg_left V' (show 0≤C^4 by positivity)]

#print axioms actual_outer_log_power_bounded_by_any_small_power
#print axioms actual_outer_same_weak_hessian_pays_conformal_metric_matrix_jet
end
end EMClassification.Tod3.SpinClifford
