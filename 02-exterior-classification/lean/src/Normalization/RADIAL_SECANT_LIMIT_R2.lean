import TOD2_NORM_RADIAL_KILLING_BOUND_R2

/-! Reading the slope at infinity on THE SAME ray:
convergence of the actual derivative implies convergence of T(r)/r.
No uniform-in-direction convergence is presumed in this step. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000

theorem norm_radial_secants_follow_derivative {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (V D : ℝ→X) (w : X) (R : ℝ)
    (reg : ∀r≥R,HasDerivAt V (D r) r)
    (contD : ContinuousOn D (Ici R))
    (slope : Tendsto D atTop (𝓝 w)) :
    Tendsto (fun r:ℝ=> r⁻¹ • V r) atTop (𝓝 w) := by
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨r₀,H⟩ := Metric.tendsto_atTop.mp slope (ε/4) (by positivity)
  let a := max 1 (max R r₀)
  have ha : 1≤a := le_max_left _ _
  have haR : R≤a := (le_max_left R r₀).trans (le_max_right _ _)
  have h₀ : r₀≤a := (le_max_right R r₀).trans (le_max_right _ _)
  let W := fun r:ℝ=>V r-r • w
  let F := fun r:ℝ=>D r-w
  let C := ‖W a‖
  let b := max a (4*C/ε+1)
  refine ⟨b,fun r hr=>?_⟩
  have ar : a≤r := (le_max_left _ _).trans hr
  have rp : 0<r := zero_lt_one.trans_le (ha.trans ar)
  have far : 4*C/ε+1≤r := (le_max_right _ _).trans hr
  have hprod : 4*C/ε≤r := (le_add_of_nonneg_right zero_le_one).trans far
  have char : 4*C≤r*ε := (div_le_iff₀ ε0).mp hprod
  have DF (y : ℝ) (hy : R≤y) : HasDerivAt W (F y) y := by
    have h := (hasDerivAt_id' y).smul_const w
    rw [one_smul] at h
    exact (reg y hy).sub h
  have X : ContinuousOn W (Icc a r) :=
    fun x hx=>(DF x (haR.trans hx.1)).continuousAt.continuousWithinAt
  have c : ContinuousOn F (Icc a r) := (contD.mono (fun x hx=>haR.trans hx.1)).sub continuousOn_const
  have p (t : ℝ) (ht : t∈Icc a r) : ‖F t‖≤ε/4 := by
    exact (by simpa only [dist_eq_norm] using H t (h₀.trans ht.1) : ‖D t-w‖<ε/4).le
  have I := norm_original_radial_fundamental_bound W F (fun _=>ε/4) ar X c continuousOn_const
    (fun y hy=>DF y (haR.trans hy.1.le)) p
  rw [intervalIntegral.integral_const,smul_eq_mul] at I
  have B : ‖W r‖≤r*ε/2 := by
    have G := norm_add_le (W r-W a) (W a)
    rw [sub_add_cancel] at G
    have apos : 0≤a := zero_le_one.trans ha
    have hs : 0≤a*ε := mul_nonneg apos ε0.le
    have G' : ‖W r‖≤‖W r-W a‖+C := G
    nlinarith only [G',I,char,hs]
  rw [dist_eq_norm]
  have eq : r⁻¹ • V r-w=r⁻¹ • W r := by
    dsimp only [W]
    rw [smul_sub,smul_smul,inv_mul_cancel₀ rp.ne',one_smul]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
  have U := mul_le_mul_of_nonneg_left B (inv_nonneg.mpr rp.le)
  have S : r⁻¹*(r*ε/2)=ε/2 := by field_simp
  exact (U.trans_eq S).trans_lt (by linarith only [ε0])

end
end EMClassification
#print axioms EMClassification.norm_radial_secants_follow_derivative
