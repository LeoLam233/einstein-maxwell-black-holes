import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_COFACTOR_DENSITY_R6

/-! Component consequences of the actual preharmonic AF two-jets:
the true densitized inverse has identical orders on the same end.
The radius is increased only to keep the genuine determinant negative. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1450000 in
theorem norm_actual_written_original_rest_density_relative_end_two_jets
    (g:SpaceModel→Matrix Ix4 Ix4 ℝ) (R δ:ℝ) (δ0:0<δ)
    (W:∀i j:Ix4,∃A≥0,NormActualRelativeEndTwoJet (fun y=>g y i j) (originalRestFlatMetric i j)
      {x:SpaceModel|R<‖x‖} δ A) :
    ∃S≥R,(∀x:SpaceModel,S<‖x‖→(g x).det<0) ∧
      ∀i j:Ix4,∃C≥0,NormActualRelativeEndTwoJet (fun y=>normActualWrittenLorentzDensity g y i j)
        (originalRestFlatMetric i j) {x:SpaceModel|S<‖x‖} δ C := by
  let O:={x:SpaceModel|R<‖x‖}
  obtain ⟨B,B0,BD⟩ := norm_actual_relative_end_determinant_two_jet g originalRestFlatMetric O δ δ0.le W
  rw [originalRestFlatMetric_det] at BD
  have Q : Tendsto (fun r:ℝ=>B*r^(-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop δ0).const_mul B
  obtain ⟨T,Tb⟩ := eventually_atTop.1 (Q.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  let S:=max R T
  let E:={x:SpaceModel|S<‖x‖}
  have Er : E⊆O := fun _ h=>(le_max_left R T).trans_lt h
  have Bnd (x:SpaceModel) (X:x∈E) : (1/2:ℝ)≤ -(g x).det := by
    have ρT : T≤normHarmonicRadius x := by
      have J : T<‖x‖ := (le_max_right R T).trans_lt X
      unfold normHarmonicRadius
      linarith only [J]
    have H := (BD x (Er X)).value.trans (Tb _ ρT).le
    have J := (abs_le.mp H).2
    linarith only [J]
  refine ⟨S,le_max_left _ _,fun x X=>by linarith only [Bnd x X],fun i j=>?_⟩
  let f:=fun y=> -(g y).det
  let h:=fun y=>Real.sqrt (f y)
  let b:=B+2*B^2
  let c:=2*b+(2+4*b+(16*b^2+4*b))
  have b0 : 0≤b := by unfold b;positivity
  have c0 : 0≤c := by unfold c;positivity
  have I : NormActualRelativeEndTwoJet (fun y=> -(h y)⁻¹) (-1) E δ c := by
    intro x X
    let ρ:=normHarmonicRadius x
    have r0 := norm_harmonic_radius_positive x
    have r1 : 1≤ρ := by unfold ρ normHarmonicRadius;exact le_add_of_nonneg_right (norm_nonneg _)
    have w0 : 0≤ρ^(-δ) := Real.rpow_nonneg r0.le _
    have w1 : 0≤ρ^(-1-δ) := Real.rpow_nonneg r0.le _
    have w2 : 0≤ρ^(-2-δ) := Real.rpow_nonneg r0.le _
    have t : (ρ^(-1-δ))^2≤ρ^(-2-δ) := by
      rw [pow_two,←Real.rpow_add r0]
      exact Real.rpow_le_rpow_of_exponent_le r1 (by linarith only [δ0])
    have P : NormWeightedCartesianJet f 1 x (B*ρ^(-δ)) (B*ρ^(-1-δ)) (B*ρ^(-2-δ)) := by
      simpa only [f,neg_one_mul,abs_neg,abs_one,one_mul,neg_neg] using
        norm_weighted_cartesianJet_scale (-1) _ _ x _ _ _ (BD x (Er X))
    have J := norm_actual_relative_two_jet_positive_sqrt f x B _ _ _ B0 w0 w1 w2 t (Bnd x X) P
    have K : (1/2:ℝ)≤h x := by
      change (1/2:ℝ)≤Real.sqrt (-(g x).det)
      have p : (1/2:ℝ)≤Real.sqrt (1/2:ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
      exact p.trans (Real.sqrt_le_sqrt (Bnd x X))
    have V := norm_actual_relative_two_jet_inverse_one h x b _ _ _ b0 w0 w1 w2 t K J
    simpa only [c,neg_one_mul,abs_neg,abs_one,one_mul] using
      norm_weighted_cartesianJet_scale (-1) _ _ x _ _ _ V
  obtain ⟨A,A0,AP⟩ := norm_actual_relative_end_adjugate_two_jet g originalRestFlatMetric O δ δ0.le W i j
  let d := originalRestFlatMetric.adjugate i j
  have AE : NormActualRelativeEndTwoJet (fun x=>(g x).adjugate i j) d E δ A :=
    fun x X=>AP x (Er X)
  have prod := norm_actual_relative_end_two_jet_mul (fun y=> -(h y)⁻¹) (fun y=>(g y).adjugate i j)
    (-1) d E δ c A δ0.le c0 A0 I AE
  refine ⟨c*(|d|+A)+(|(-1:ℝ)|+c)*A+2*c*A,by positivity,?_⟩
  simpa only [h,f,d,neg_one_mul,norm_actual_original_flat_adjugate_is_negative_metric,neg_neg,
    normActualWrittenLorentzDensity] using prod

end
end EMClassification
#print axioms EMClassification.norm_actual_written_original_rest_density_relative_end_two_jets
