import C30RSeatHorizontalClockGerm
import C30RSeatHorizontalCompactLapse
import TOD4_TOD5_GRAPH_ACTUAL_TRUE_CORE_ERNST_RANK_FACTORS_KEEP_COMMON_POSITIVE_BOUNDS_DOWN_TO_ZERO_R2

namespace EMClassification.Tod4
open Set Filter Matrix Function
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section

private theorem c30rTod5_the_fractional_sharp_parameter_changes_with_one_explicit_bound
    (s t : ℝ) (s0 : 0≤s) (t0 : 0≤t) :
    |c30rSourceLambda t-c30rSourceLambda s|≤2*|t-s| := by
  have s1 : 0<1+s := by linarith
  have t1 : 0<1+t := by linarith
  have R : c30rSourceLambda t-c30rSourceLambda s=2*(s-t)/((1+t)*(1+s)) := by
    unfold c30rSourceLambda
    field_simp [s1.ne',t1.ne']
    <;> ring
  rw [R,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_pos (mul_pos t1 s1),abs_sub_comm s t]
  exact div_le_self (mul_nonneg (by norm_num) (abs_nonneg _))
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

private theorem c30rTod5_same_rank_coefficient_changes_uniformly_on_the_true_bounded_core
    (s t f M : ℝ) (sS : s∈Icc (0:ℝ) 1) (tS : t∈Icc (0:ℝ) 1)
    (hf : |f|≤M) :
    |sharpC (c30rSourceLambda t) f-sharpC (c30rSourceLambda s) f|≤
      4*(1+M)*|t-s| := by
  have M0 : 0≤M := (abs_nonneg _).trans hf
  obtain ⟨a0,a1⟩ := c30rLambda_price s sS
  obtain ⟨b0,b1⟩ := c30rLambda_price t tS
  let a := c30rSourceLambda s
  let b := c30rSourceLambda t
  have ab0 : 0≤a+b := add_nonneg a0 b0
  have ab2 : a+b≤2 := by change c30rSourceLambda s+c30rSourceLambda t≤2; linarith only [a1,b1]
  have S : sharpC b f-sharpC a f=(b-a)*(2-(b+a)*f) := by unfold sharpC; ring
  have L : |2-(b+a)*f|≤2+2*M := by
    calc
      _ ≤ |(2:ℝ)|+|(b+a)*f| := abs_sub _ _
      _ = 2+(a+b)*|f| := by rw [abs_mul,add_comm b a,abs_of_nonneg ab0,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      _ ≤ _ := add_le_add_right (mul_le_mul ab2 hf (abs_nonneg _) (by norm_num)) _
  change |sharpC b f-sharpC a f|≤_
  rw [S,abs_mul]
  calc
    _ ≤ (2*|t-s|)*(2+2*M) := mul_le_mul
      (c30rTod5_the_fractional_sharp_parameter_changes_with_one_explicit_bound s t sS.1 tS.1)
      L (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
    _ = _ := by ring

/-- Written at its literal four coordinates, the same graph's conormal
pays the rank-time identity, with the stationary evaluation fixed to 1.
In particular this is valid in an ergoregion: it does not divide by g(T,T). -/
theorem c30rTod5_same_written_graph_compares_its_two_true_sharp_pressures
    (g : Cov2) (z : SpaceTimeModel) (p : GraphSlopeField)
    (s t A B : ℝ) (gu : IsUnit (g z).det) (gs : (g z).transpose=g z)
    (Ap : 0<A) (Bp : 0<B)
    (sS : s∈Icc (0:ℝ) 1) (tS : t∈Icc (0:ℝ) 1) (f₁ : sharpNorm (g z) stationTime<1) :
    let f := sharpNorm (g z) stationTime
    let Gs : Cov2 := fun x=>horizontalSharpMetric (g x) stationTime (c30rSourceLambda s) A
    let Gt : Cov2 := fun x=>horizontalSharpMetric (g x) stationTime (c30rSourceLambda t) B
    B*stationaryGraphPressure Gt p z =
      A*stationaryGraphPressure Gs p z + sharpC (c30rSourceLambda s) f-sharpC (c30rSourceLambda t) f := by
  intro f Gs Gt
  let θ := actualFillingTimeGraphConormal (p z)
  have cov : θ ⬝ᵥ stationTime=1 := by
    simp only [dotProduct,stationTime,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,θ,actualFillingTimeGraphConormal,Fin.cases_zero]
  obtain ⟨a,b⟩ := c30rLambda_price s sS
  obtain ⟨c,d⟩ := c30rLambda_price t tS
  have qs := (sharp_parameters_positive _ _ a b f₁).1
  have qt := (sharp_parameters_positive _ _ c d f₁).1
  have sym (ell H : ℝ) :
      (horizontalSharpMetric (g z) stationTime ell H).transpose=
        horizontalSharpMetric (g z) stationTime ell H := by
    have G (i j : Ix4) : g z j i=g z i j := congrArg (fun m : R4=>m i j) gs
    ext i j
    simp only [horizontalSharpMetric,horizontalSharpBase,Matrix.transpose_apply,
      Matrix.smul_apply,Matrix.sub_apply,rankTerm_slot,smul_eq_mul,G i j]
    ring
  have P₀ := actualFilling_true_pressure_same_full_conormal_quadratic Gs p z
    (by change ((horizontalSharpMetric (g z) stationTime (c30rSourceLambda s) A)⁻¹).transpose=_
        rw [Matrix.transpose_nonsing_inv,sym])
  have P₁ := actualFilling_true_pressure_same_full_conormal_quadratic Gt p z
    (by change ((horizontalSharpMetric (g z) stationTime (c30rSourceLambda t) B)⁻¹).transpose=_
        rw [Matrix.transpose_nonsing_inv,sym])
  have E := horizontalSharp_rank_time_same_graph (g z) stationTime θ
    (c30rSourceLambda s) (c30rSourceLambda t) A B gu gs Ap.ne' Bp.ne' qs.ne' qt.ne' cov
  rw [P₀,P₁]
  simp only [Matrix.smul_mulVec,dotProduct_smul] at E
  change B*( -(θ ⬝ᵥ ((horizontalSharpMetric (g z) stationTime (c30rSourceLambda t) B)⁻¹ *ᵥ θ)))=
    A*( -(θ ⬝ᵥ ((horizontalSharpMetric (g z) stationTime (c30rSourceLambda s) A)⁻¹ *ᵥ θ)))+
    sharpC (c30rSourceLambda s) f-sharpC (c30rSourceLambda t) f
  linear_combination -E

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- On a buffered compact block choose any one late physical graph
whose pressure has the true uniform lower bound. The very same
conormal is temporal throughout the nearby true horizontal family
(including on the t=0 side of the limiting half band). All coefficients
and both pressures refer to the original source clock and physical
Ernst family. No separate observer, spatial speed or replacement
family of covectors is supplied. -/
theorem c30rTod5_a_fixed_original_graph_is_a_true_temporal_comparison_clock_for_all_nearby_sharp_parameters
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (hz : c30rInsideSource H p z)
    (w : SpaceModel→ℝ) (s t h₀ H₀ k M : ℝ)
    (hh : 0<h₀) (H₀p : 0<H₀) (kp : 0<k)
    (sS : s∈Icc (0:ℝ) 1) (tS : t∈Icc (0:ℝ) 1)
    (gSym : (c30rSourceMetric D p z).transpose=c30rSourceMetric D p z)
    (gUnit : IsUnit (c30rSourceMetric D p z).det)
    (fTrue : -H.g (c30rSourceRoom D p z) (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z))<1)
    (fM : |sharpNorm (c30rSourceMetric D p z) stationTime|≤M)
    (floor : k≤stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) z)
    (close : 4*(1+M)*|t-s|≤h₀*k/2) :
    let A := fun u : ℝ=> (c30rSourceL D Q p u z)^(-(2/3):ℝ)*
      actualPhysicalD H Q.a Q.b Q.ψ u (c30rSourceRoom D p z)
    h₀≤A s → A t≤H₀ →
    h₀*k/(2*H₀)≤stationaryGraphPressure (c30rGSharpFromOriginal D Q p t) (c30rHeightSlope w) z := by
  intro A lower upper
  let g := c30rSourceMetric D p
  let Gs := c30rGSharpFromOriginal D Q p s
  let Gt := c30rGSharpFromOriginal D Q p t
  let p₀ := c30rHeightSlope w
  let f := sharpNorm (g z) stationTime
  have f₀ : f<1 := by
    change sharpNorm (c30rSourceMetric D p z) stationTime<1
    rw [c30rSourceMetricClock D p z hz]
    exact fTrue
  have P (u : ℝ) (uS : u∈Icc (0:ℝ) 1) : 0<A u := by
    have fd := (c30rPhysicalLUniformFloor D Q p z fTrue)
    have Lpos := fd.1.trans_le (fd.2 u uS).2
    have DP : 0<actualPhysicalD H Q.a Q.b Q.ψ u (c30rSourceRoom D p z) := by
      have zC := (fd.2 u uS).1
      change 0<actualPhysicalD H Q.a Q.b Q.ψ u (c30rSourceRoom D p z)/
        (1-c30rSourceLambda u*(-H.g (c30rSourceRoom D p z)
          (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z)))) at Lpos
      exact (div_pos_iff_of_pos_right zC).mp Lpos
    exact mul_pos (Real.rpow_pos_of_pos Lpos _) DP
  have E := c30rTod5_same_written_graph_compares_its_two_true_sharp_pressures
    g z p₀ s t (A s) (A t) gUnit gSym (P s sS) (P t tS) sS tS f₀
  change A t*stationaryGraphPressure Gt p₀ z = A s*stationaryGraphPressure Gs p₀ z+
    sharpC (c30rSourceLambda s) f-sharpC (c30rSourceLambda t) f at E
  have defect := c30rTod5_same_rank_coefficient_changes_uniformly_on_the_true_bounded_core s t f M sS tS fM
  have B : sharpC (c30rSourceLambda t) f-sharpC (c30rSourceLambda s) f≤h₀*k/2 :=
    (le_abs_self _).trans (defect.trans close)
  have X : h₀*k≤A s*stationaryGraphPressure Gs p₀ z :=
    mul_le_mul lower floor kp.le ((P s sS).le)
  have a : h₀*k/2≤A t*stationaryGraphPressure Gt p₀ z := by linarith only [E,B,X]
  have pos := (mul_pos_iff_of_pos_left (P t tS)).mp ((by positivity : 0<h₀*k/2).trans_le a)
  apply (div_le_iff₀ (show 0<2*H₀ by positivity)).mpr
  have b := mul_le_mul_of_nonneg_right upper pos.le
  linarith only [a,b]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_a_fixed_original_graph_is_a_true_temporal_comparison_clock_for_all_nearby_sharp_parameters
