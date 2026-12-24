import TOD4_GRAPH_ACTUAL_ANGLE_NORMAL_TRACE_R2
import TOD4_GRAPH_ACTUAL_ANGLE_PAIR_DERIVATIVES_R2

/-! Exact second derivative and absorption on the true graph.
The k, normal, temporal observer and metric are all from the same
immersion. The two prices are covariant jets in this formula, rather
than a replacement Laplace operator. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_angle_mixed_absorb (Q v C R P W : ℝ)
    (hQ : 0≤Q) (hv : 1≤v) (_hC : 0≤C)
    (hR : |R|≤C*v^3) (hP : |P|≤3*C*Real.sqrt Q*v^2) (hW : |W|≤C*v^3) :
    (19/20)*Q*v-(2*C+180*C^2)*v^3 ≤ Q*v-R-2*P-W := by
  have hv₀ : 0≤v := zero_le_one.trans hv
  have hs := sq_nonneg (Real.sqrt Q-60*C*v)
  have hs' : 6*C*Real.sqrt Q*v≤(1/20)*Q+180*C^2*v^2 := by
    have hid : (Real.sqrt Q-60*C*v)^2=Q-120*C*Real.sqrt Q*v+3600*C^2*v^2 := by
      have hsq := Real.sq_sqrt hQ
      calc
        _ = (Real.sqrt Q)^2-120*C*Real.sqrt Q*v+3600*C^2*v^2 := by ring
        _ = _ := by rw [hsq]
    rw [hid] at hs
    linarith only [hs]
  have hs'' := mul_le_mul_of_nonneg_right hs' hv₀
  have hr := (le_abs_self R).trans hR
  have hp := (le_abs_self P).trans hP
  have hw := (le_abs_self W).trans hW
  linarith only [hs'',hr,hp,hw]

theorem actualGraph_angle_laplace_true_terms_bound
    (G : Cov2) (j n V : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (z : Ix3→SpaceModel) (k : Ix3→Ix3→SpaceModel→ℝ) (C : ℝ) (hC : 0≤C)
    (M : MetricConnectionAt G (j x))
    (hNear : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y) ∧ DifferentiableAt ℝ j y ∧
      DifferentiableAt ℝ n y ∧ DifferentiableAt ℝ V y)
    (hj : ContDiffAt ℝ (1+1) j x) (hn : ContDiffAt ℝ (1+1) n x)
    (hV : ContDiffAt ℝ (1+1) V x) (hk : ∀ i l,DifferentiableAt ℝ (k i l) x)
    (hW : ∀ i,(fun y=>normCutPullNabla G j n y (z i)) =ᶠ[𝓝 x]
      (fun y=>∑ l : Ix3,k i l y • fderiv ℝ j y (z l)))
    (hSplit : ∀ i l,immersionSecond G j x (z i) (z l)=k i l x • n x)
    (hv : 1≤ -chartB G (j x) (n x) (V x))
    (hR : |∑ i : Ix3,∑ l : Ix3,(fderiv ℝ (k i l) x (z i))*
      chartB G (j x) (fderiv ℝ j x (z l)) (V x)|≤C*(-chartB G (j x) (n x) (V x))^3)
    (hP : ∀ i,|chartB G (j x) (normCutPullNabla G j n x (z i))
      (normCutPullNabla G j V x (z i))|≤
        C*Real.sqrt (∑ a : Ix3,∑ b : Ix3,(k a b x)^2)*(-chartB G (j x) (n x) (V x))^2)
    (hVV : |∑ i : Ix3,chartB G (j x) (n x)
      (normCutPullNabla G j (fun y=>normCutPullNabla G j V y (z i)) x (z i))|≤
        C*(-chartB G (j x) (n x) (V x))^3) :
    let g := chartB G (j x)
    let v := -g (n x) (V x)
    let Q := ∑ i : Ix3,∑ l : Ix3,(k i l x)^2
    (19/20)*Q*v-(2*C+180*C^2)*v^3 ≤
      -(∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ (graphWrittenPair G j n V) y (z i)) x (z i)) := by
  let g := chartB G (j x)
  let v := -g (n x) (V x)
  let Q := ∑ i : Ix3,∑ l : Ix3,(k i l x)^2
  let R := ∑ i : Ix3,∑ l : Ix3,(fderiv ℝ (k i l) x (z i))*g (fderiv ℝ j x (z l)) (V x)
  let P := fun i : Ix3 => g (normCutPullNabla G j n x (z i)) (normCutPullNabla G j V x (z i))
  let W := fun i : Ix3 => g (n x)
    (normCutPullNabla G j (fun y=>normCutPullNabla G j V y (z i)) x (z i))
  let N := fun i : Ix3=>g
    (normCutPullNabla G j (fun y=>normCutPullNabla G j n y (z i)) x (z i)) (V x)
  have hQ : 0≤Q := Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun l _=>sq_nonneg (k i l x)
  have hPb : |∑ i : Ix3,P i|≤3*C*Real.sqrt Q*v^2 := by
    calc
      _ ≤ ∑ i : Ix3,|P i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Ix3,C*Real.sqrt Q*v^2 := Finset.sum_le_sum fun i _=>hP i
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hN : -(∑ i : Ix3,N i)=v*Q-R :=
    actualGraph_laplace_normal_pair_read G j n x z k (V x) hj hk hW hSplit
  have hTerm (i : Ix3) :
      fderiv ℝ (fun y=>fderiv ℝ (graphWrittenPair G j n V) y (z i)) x (z i)=
        N i+P i+P i+W i :=
    graphWrittenPair_actual_second G j n V x (z i) (z i) M hNear hj hn hV
  have hS := actualGraph_angle_mixed_absorb Q v C R (∑ i : Ix3,P i) (∑ i : Ix3,W i)
    hQ hv hC hR hPb hVV
  change (19/20)*Q*v- (2*C+180*C^2)*v^3 ≤ _
  simp_rw [hTerm,Finset.sum_add_distrib]
  linarith only [hS,hN]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_angle_mixed_absorb
#print axioms EMClassification.Tod4.actualGraph_angle_laplace_true_terms_bound
