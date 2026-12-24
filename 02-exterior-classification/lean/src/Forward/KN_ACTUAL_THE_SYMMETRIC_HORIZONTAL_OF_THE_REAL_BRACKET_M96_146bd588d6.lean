import TOD2_FORWARD_KN_ACTUAL_KOSZUL_COMPARISON_BETWEEN_THE_TRUE_LOCAL_ELECTROVAC_HORIZONTAL_FRAME_AND_THE_CANONICAL_SECTION_SHOWS_EXACTLY_THE_THREE_SIGNED_TIME_BRACKET_TERMS_IN_ALL_CONNECTION_COLUMNS_M94
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_three_physical_vertical_Koszul_rows_lead_to_the_exact_negative_half_symmetric_shift_curl_price_on_the_two_original_horizontal_second_forms
    (P C:Ix4→Ix4→Ix4→ℝ) (G Ω:FourMatrix) (N:ℝ) (np:0<N) (X:Ix3→ℝ) (n:Ix4→ℝ)
    (ns:∀k:Ix3,n k.succ= -X k/N) (no:∀a,Ω a 0=0) (sk:∀a b,Ω a b= -Ω b a)
    (raw:∀a b d,2*(P a b d-C a b d)=Ω a b*G 0 d-Ω b d*G 0 a+Ω d a*G 0 b)
    (a b:Ix3):
    let Z:=fun i:Ix3=>∑k:Ix3,Ω i.succ k.succ*X k
    let h:=(∑l:Ix4,n l*(P a.succ b.succ l+P b.succ a.succ l))
    let h₀:=(∑l:Ix4,n l*(C a.succ b.succ l+C b.succ a.succ l))
    (-h/2= -h₀/2-(G 0 a.succ*Z b+G 0 b.succ*Z a)/(2*N)):=by
  intro Z h h₀
  have r(l:Ix4):P a.succ b.succ l+P b.succ a.succ l=(C a.succ b.succ l+C b.succ a.succ l)-
      (G 0 a.succ*Ω b.succ l+G 0 b.succ*Ω a.succ l):=by
    have v:=raw a.succ b.succ l
    have u:=raw b.succ a.succ l
    rw [sk l a.succ] at v
    rw [sk b.succ a.succ,sk l b.succ] at u
    linarith only [v,u]
  have contracted(i:Ix3):(∑l:Ix4,n l*Ω i.succ l)= -Z i/N:=by
    rw [Fin.sum_univ_succ,no,mul_zero,zero_add]
    change (∑k:Ix3,n k.succ*Ω i.succ k.succ)= -(∑k:Ix3,Ω i.succ k.succ*X k)/N
    simp_rw [ns]
    calc
      _=∑k:Ix3, -(Ω i.succ k.succ*X k)/N:=by apply Finset.sum_congr rfl;intro k _;ring
      _=_:=by rw [←Finset.sum_div,Finset.sum_neg_distrib]
  have hvalue:h=h₀-(G 0 a.succ*(-Z b/N)+G 0 b.succ*(-Z a/N)):=by
    change (∑l:Ix4,n l*(P a.succ b.succ l+P b.succ a.succ l))=_
    calc
      _=∑l:Ix4,(n l*(C a.succ b.succ l+C b.succ a.succ l)-(G 0 a.succ*(n l*Ω b.succ l)+G 0 b.succ*(n l*Ω a.succ l))):=by
        apply Finset.sum_congr rfl;intro l _;rw [r];ring
      _=_:=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,contracted,contracted]
  rw [hvalue]
  field_simp [np.ne']; ring

theorem kn_actual_the_actual_ambient_Levi_Civita_of_the_point_matched_horizontal_section_and_the_canonical_coordinate_section_have_the_signed_half_shift_cross_curl_second_form_difference_in_all_native_spatial_rows
    (G V:Cov2) (x:E) (gc:MetricConnectionAt G x) (vc:MetricConnectionAt V x)
    (e:Ix4→E→E) (Q:FourMatrix) (reg:∀a,DifferentiableAt ℝ (e a) x) (matchAt:∀a,e a x=eAxis a)
    (met:∀a b,(fun z=>chartB V z (e a z) (e b z))=ᶠ[𝓝 x](fun z=>G z a b))
    (bracket:∀a b,chartTrueFieldBracket (e a) (e b) x=Q a b • e 0 x)
    (N:ℝ) (np:0<N) (X:Ix3→ℝ) (n:E)
    (ns:∀k:Ix3,n k.succ= -X k/N) (no:∀a,Q a 0=0) (sk:∀a b,Q a b= -Q b a) (a b:Ix3):
    let Z:=fun i:Ix3=>∑k:Ix3,Q i.succ k.succ*X k
    let V₁:=fun i j:Ix3=>chartB V x (normChartNabla V (e j.succ) x (e i.succ x)) n
    let V₀:=fun i j:Ix3=>chartB G x (normChartNabla G (fun _=>eAxis j.succ) x (eAxis i.succ)) n
    (-(V₁ a b+V₁ b a)/2= -(V₀ a b+V₀ b a)/2-(G x 0 a.succ*Z b+G x 0 b.succ*Z a)/(2*N)):=by
  intro Z V₁ V₀
  let P:=fun a b d:Ix4=>chartB V x (normChartNabla V (e b) x (e a x)) (e d x)
  let C:=fun a b d:Ix4=>chartB G x (normChartNabla G (fun _=>eAxis b) x (eAxis a)) (eAxis d)
  have pr:=kn_actual_the_three_physical_vertical_Koszul_rows_lead_to_the_exact_negative_half_symmetric_shift_curl_price_on_the_two_original_horizontal_second_forms P C (G x) Q N np X n.ofLp ns no sk
    (kn_actual_two_true_Levi_Civita_connections_in_one_common_point_matched_chart_differ_in_their_written_lowered_columns_by_exactly_the_three_vertical_bracket_Koszul_slots G V x gc vc e Q reg matchAt met bracket) a b
  have expand (B:E→L[ℝ]ℝ): (∑l:Ix4,n l*B (eAxis l))=B n:=by
    have yy:=congrArg B (sum_smul_eAxis n)
    simpa only [map_sum,map_smul,smul_eq_mul] using yy
  have exP (i j:Ix3):(∑l:Ix4,n l*P i.succ j.succ l)=V₁ i j:=by
    unfold P V₁;simp_rw [matchAt];exact expand _
  have exC (i j:Ix3):(∑l:Ix4,n l*C i.succ j.succ l)=V₀ i j:=expand _
  change -(∑l:Ix4,n l*(P a.succ b.succ l+P b.succ a.succ l))/2= -(∑l:Ix4,n l*(C a.succ b.succ l+C b.succ a.succ l))/2-_ at pr
  simpa only [mul_add,Finset.sum_add_distrib,exP,exC] using pr

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_actual_ambient_Levi_Civita_of_the_point_matched_horizontal_section_and_the_canonical_coordinate_section_have_the_signed_half_shift_cross_curl_second_form_difference_in_all_native_spatial_rows
