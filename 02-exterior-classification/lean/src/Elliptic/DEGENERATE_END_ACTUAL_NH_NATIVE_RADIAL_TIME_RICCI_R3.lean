import TOD4_DEGENERATE_END_ACTUAL_NH_NATIVE_SCREEN_RICCI
import TOD4_DEGENERATE_END_ACTUAL_NH_NATIVE_CONNECTION_TRACE_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_TIME_RADIAL_CONNECTION_R2

/-! Actual vr Ricci of the same physical near-horizon metric,
with division-free first derivatives taken before restriction. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenDivergenceRaisedH
    (h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : ℝ :=
  (∑ k : Fin 2,chartPartial (fun y=>actualNHScreenRaisedH h₁ h₂ a b c y k) x (actualNHScreenIx k))+
  ∑ k : Fin 2,∑ l : Fin 2,actualNHScreenChristoffel a b c x k k l*actualNHScreenRaisedH h₁ h₂ a b c x l

theorem actualNH_true_upper_time_radial_zero
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0) :
    christoffel (actualNHTailMetric ellV h₁ h₂ a b c) x 0 0 1=0 := by
  have T := gnc_written_true_time_Christoffel (fun y=>axisRead 1 y*(axisRead 1 y*ellV y))
    (fun y=>axisRead 1 y*h₁ y) (fun y=>axisRead 1 y*h₂ y) a b c x d 0 1
  have Z := gnc_written_radial_column_derivative_zero (fun y=>axisRead 1 y*(axisRead 1 y*ellV y))
    (fun y=>axisRead 1 y*h₁ y) (fun y=>axisRead 1 y*h₂ y) a b c x 1 0
  rw [Z,neg_zero,zero_div] at T
  exact T

theorem actualNH_true_radial_time_trace_differentiated
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (r : axisRead 1 x=0)
    (C : ∀ᶠ y in 𝓝 x,gncScreenDet (a y) (b y) (c y)≠0 ∧
      DifferentiableAt ℝ ellV y ∧ DifferentiableAt ℝ h₁ y ∧ DifferentiableAt ℝ h₂ y ∧
      chartPartial ellV y 1=0 ∧ chartPartial h₁ y 1=0 ∧ chartPartial h₂ y 1=0)
    (DS : DifferentiableAt ℝ (fun y=>ellV y-actualNHScreenNormSquared h₁ h₂ a b c y/2) x)
    (DH : ∀ k,DifferentiableAt ℝ (fun y=>actualNHScreenRaisedH h₁ h₂ a b c y k) x)
    (T : ∀ᶠ y in 𝓝 x,∀ a₀ b₀,chartPartial (fun z=>actualNHTailMetric ellV h₁ h₂ a b c z a₀ b₀) y 0=0)
    (D : ∀ k : Ix4,DifferentiableAt ℝ (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c) y k 0 k) x) :
    actualNHTrueRicciDerivativeTrace (actualNHTailMetric ellV h₁ h₂ a b c) x 0 1=
      ellV x-actualNHScreenNormSquared h₁ h₂ a b c x/2+
      (∑ k : Fin 2,chartPartial (fun y=>actualNHScreenRaisedH h₁ h₂ a b c y k) x (actualNHScreenIx k))/2 := by
  let g := actualNHTailMetric ellV h₁ h₂ a b c
  let E := fun (k : Ix4) y=>christoffel g y k 0 1
  let s := actualNHScreenIx
  have H : ∀ y a₀ b₀,g y a₀ b₀=g y b₀ a₀ :=
    actualNH_written_metric_is_symmetric ellV h₁ h₂ a b c
  have inv : ∀ y a₀ b₀,((g y)⁻¹) a₀ b₀=((g y)⁻¹) b₀ a₀ := by
    intro y a₀ b₀
    have S : (g y).transpose=g y := Matrix.ext (fun i j=>H y j i)
    have SI : ((g y)⁻¹).transpose=(g y)⁻¹ := by rw [Matrix.transpose_nonsing_inv,S]
    exact (congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A a₀ b₀) SI).symm
  have tr0 := actualNH_same_stationary_time_trace_r_derivative_zero g x (Eventually.of_forall inv) H T D
  have Z : E 0=ᶠ[𝓝 x](fun _=>0) := C.mono (fun y Y=>
    actualNH_true_upper_time_radial_zero ellV h₁ h₂ a b c y Y.1)
  have Z' : chartPartial (E 0) x 0=0 := by
    unfold chartPartial
    rw [Z.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,_root_.zero_apply]
  have R : chartPartial (E 1) x 1=ellV x-actualNHScreenNormSquared h₁ h₂ a b c x/2 := by
    have R := actualNH_same_true_radial_time_Christoffel_derivative_on_horizon ellV h₁ h₂ a b c x r C DS
    have same : E 1=(fun y=>christoffel g y 1 1 0) := funext (fun y=>
      actualNH_same_Christoffel_lower_slots_symmetric g y 1 0 1 (fun z=>H z 0 1))
    rw [same]
    exact R
  have A (k : Fin 2) :
      chartPartial (E (s k)) x (s k)=
        chartPartial (fun y=>actualNHScreenRaisedH h₁ h₂ a b c y k) x (s k)/2 := by
    let F := fun y=>actualNHScreenRaisedH h₁ h₂ a b c y k
    have EQ : E (s k)=ᶠ[𝓝 x](fun y=>F y/2) := by
      filter_upwards [C] with y P
      have d₀ (i : Fin 2) : DifferentiableAt ℝ (actualNHScreenOneForm h₁ h₂ i) y := by
        fin_cases i
        · exact P.2.2.1
        · exact P.2.2.2.1
      have d₁ (i : Fin 2) : chartPartial (actualNHScreenOneForm h₁ h₂ i) y 1=0 := by
        fin_cases i
        · exact P.2.2.2.2.2.1
        · exact P.2.2.2.2.2.2
      change christoffel g y (s k) 0 1=_
      rw [actualNH_same_Christoffel_lower_slots_symmetric g y (s k) 0 1 (fun z=>H z 0 1)]
      rw [actualNH_true_upper_screen_time_radial_is_raised_same_h ellV h₁ h₂ a b c y P.1 k d₀ d₁]
      unfold F actualNHScreenRaisedH
      (simp only [Fin.sum_univ_two]; rfl)
    unfold chartPartial
    have ee : (fun y=>F y/2)=(fun y=>(2:ℝ)⁻¹ • F y) := by
      funext y
      change F y/2=(2:ℝ)⁻¹*F y
      ring
    have FF : DifferentiableAt ℝ F x := DH k
    rw [EQ.fderiv_eq,ee]
    change fderiv ℝ ((2:ℝ)⁻¹ • F) x (eAxis (s k))=fderiv ℝ F x (eAxis (s k))/2
    rw [(FF.hasFDerivAt.const_smul (2:ℝ)⁻¹).fderiv,_root_.smul_apply]
    change (2:ℝ)⁻¹*fderiv ℝ F x (eAxis (s k))=fderiv ℝ F x (eAxis (s k))/2
    ring
  change ((∑ k : Ix4,chartPartial (E k) x k)-
      (∑ k : Ix4,chartPartial (fun y=>christoffel g y k 0 k) x 1))=_
  rw [tr0,sub_zero,Fin.sum_univ_four]
  change chartPartial (E 0) x 0+chartPartial (E 1) x 1+
      chartPartial (E (s 0)) x (s 0)+chartPartial (E (s 1)) x (s 1)=_
  rw [Z',R,A 0,A 1,Fin.sum_univ_two]
  ring

theorem actualNH_true_radial_time_Ricci_on_same_sheet
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (r : axisRead 1 x=0)
    (C : ∀ᶠ y in 𝓝 x,gncScreenDet (a y) (b y) (c y)≠0 ∧
      DifferentiableAt ℝ ellV y ∧ DifferentiableAt ℝ h₁ y ∧ DifferentiableAt ℝ h₂ y ∧
      chartPartial ellV y 1=0 ∧ chartPartial h₁ y 1=0 ∧ chartPartial h₂ y 1=0)
    (DS : DifferentiableAt ℝ (fun y=>ellV y-actualNHScreenNormSquared h₁ h₂ a b c y/2) x)
    (DH : ∀ k,DifferentiableAt ℝ (fun y=>actualNHScreenRaisedH h₁ h₂ a b c y k) x)
    (T : ∀ᶠ y in 𝓝 x,∀ a₀ b₀,chartPartial (fun z=>actualNHTailMetric ellV h₁ h₂ a b c z a₀ b₀) y 0=0)
    (D : ∀ k : Ix4,DifferentiableAt ℝ (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c) y k 0 k) x)
    (aR : chartPartial a x 1=0) (bR : chartPartial b x 1=0) (cR : chartPartial c x 1=0) :
    ricci (actualNHTailMetric ellV h₁ h₂ a b c) x 0 1=
      ellV x-actualNHScreenNormSquared h₁ h₂ a b c x/2+actualNHScreenDivergenceRaisedH h₁ h₂ a b c x/2 := by
  obtain ⟨bdet,DL,D₁,D₂,-⟩ := C.self_of_nhds
  have hT := T.self_of_nhds
  have aT : chartPartial a x 0=0 := hT 2 2
  have bT : chartPartial b x 0=0 := hT 2 3
  have cT : chartPartial c x 0=0 := hT 3 3
  have P := (actualNH_true_horizon_screen_and_radial_time_Ricci_products ellV h₁ h₂ a b c x
    r bdet DL D₁ D₂ aT bT cT aR bR cR).2
  rw [actualNH_true_ricci_derivatives_and_products,
    actualNH_true_radial_time_trace_differentiated ellV h₁ h₂ a b c x r C DS DH T D,P]
  unfold actualNHScreenDivergenceRaisedH
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_true_upper_time_radial_zero
#print axioms EMClassification.Tod4.actualNH_true_radial_time_trace_differentiated
#print axioms EMClassification.Tod4.actualNH_true_radial_time_Ricci_on_same_sheet
