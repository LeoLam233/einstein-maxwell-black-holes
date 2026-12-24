import TOD4_HORIZONTAL_SHARP_ACTUAL_LAPSE_SCALE_R3
import TOD4_HORIZONTAL_CONTACT_CONTINUATION

/-! Same physical scaled lapse gap at the two actual comparison
spheres. The expression continues to s=1 without using q there;
its strictly positive threshold is uniform only for s≥δ>0. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

def actualGraphFillingContactGap (s a N_b : ℝ) : ℝ :=
  (1+s)^4/4-a^2*N_b^2

theorem actualGraph_filling_scaled_gap_same_lapse
    (s a N m N_b L : ℝ) (hM : m*L=(1+s)^2/2) (hN : L*N=a*N_b) :
    L^2*(m^2-N^2)=actualGraphFillingContactGap s a N_b := by
  unfold actualGraphFillingContactGap
  calc
    _ = (m*L)^2-(L*N)^2 := by ring
    _ = _ := by rw [hM,hN]; ring

theorem actualGraph_filling_outer_model_gap
    (s a : ℝ) (hA : a^2=1-s^2) :
    actualGraphFillingContactGap s a ((1+s)/2)=s*(1+s)^3/2 := by
  rw [actualGraphFillingContactGap,hA]
  ring

theorem actualGraph_filling_start_gap
    (a N_b : ℝ) (hA : a^2=1-(1:ℝ)^2) :
    actualGraphFillingContactGap 1 a N_b=4 := by
  rw [actualGraphFillingContactGap,hA]
  norm_num

theorem actualGraph_filling_two_comparison_spheres
    (δ s a η Nout Nin : ℝ) (hδ : 0<δ) (hds : δ≤s) (hs : s≤1)
    (hA : a^2=1-s^2) (hη : 0≤η)
    (hOut : |Nout-(1+s)/2|≤η) (hIn : |Nin|≤η)
    (hMargin : 2*η+η^2<δ*(1+δ)^3/4) :
    δ*(1+δ)^3/4 < actualGraphFillingContactGap s a Nout ∧
      δ*(1+δ)^3/4 < actualGraphFillingContactGap s a Nin := by
  have hs₀ := hδ.trans_le hds
  have ha₁ : a^2≤1 := by rw [hA]; linarith only [sq_nonneg s]
  let m := (1+s)/2
  have hm : 0≤m := by dsimp [m]; linarith only [hs₀]
  have hm₁ : m≤1 := by dsimp [m]; linarith only [hs]
  have dOut : Nout^2-m^2≤2*η+η^2 := by
    change |Nout-m|≤η at hOut
    have H := (sq_le_sq₀ (abs_nonneg _) hη).mpr hOut
    simp only [sq_abs] at H
    have h := (abs_le.mp hOut).2
    nlinarith only [H,mul_le_mul_of_nonneg_left h (by positivity : 0≤2*m),
      mul_le_mul_of_nonneg_right hm₁ hη]
  have i₂ : Nin^2≤η^2 := by
    have H := (sq_le_sq₀ (abs_nonneg _) hη).mpr hIn
    simpa only [sq_abs] using H
  have u : δ*(1+δ)^3≤s*(1+s)^3 :=
    mul_le_mul hds (pow_le_pow_left₀ (by positivity) (by linarith only [hds]) _)
      (pow_nonneg (by positivity) _) hs₀.le
  have i : s*(1+s)^3/2≤(1+s)^4/4 := by
    nlinarith only [mul_nonneg (pow_nonneg (by positivity : 0≤1+s) 3) (sub_nonneg.mpr hs)]
  have aOut : a^2*(Nout^2-m^2)≤2*η+η^2 :=
    (mul_le_mul_of_nonneg_left dOut (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right ha₁ (by positivity)).trans_eq (one_mul _))
  have aIn : a^2*Nin^2≤η^2 :=
    (mul_le_mul_of_nonneg_left i₂ (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right ha₁ (sq_nonneg _)).trans_eq (one_mul _))
  have E := actualGraph_filling_outer_model_gap s a hA
  change actualGraphFillingContactGap s a m=_ at E
  unfold actualGraphFillingContactGap at E ⊢
  exact ⟨by linarith only [u,E,aOut,hMargin],by linarith only [u,i,aIn,hMargin,hη]⟩

theorem actualGraph_filling_lapse_price_from_same_gap
    (s a D N_b Nsharp : ℝ) (hs : 0≤s) (ha : 0<a) (hD : 0<D)
    (hScale : N_b=D*Nsharp) (hGap : 0≤actualGraphFillingContactGap s a N_b) :
    Nsharp≤(1+s)^2/(2*a*D) := by
  have h : (a*N_b)^2≤((1+s)^2/2)^2 := by
    unfold actualGraphFillingContactGap at hGap
    nlinarith only [hGap]
  have hh : a*N_b≤(1+s)^2/2 := le_of_sq_le_sq h (by positivity)
  apply (le_div_iff₀ (by positivity : 0<2*a*D)).2
  rw [hScale] at hh
  nlinarith only [hh]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_filling_scaled_gap_same_lapse
#print axioms EMClassification.Tod4.actualGraph_filling_outer_model_gap
#print axioms EMClassification.Tod4.actualGraph_filling_start_gap
#print axioms EMClassification.Tod4.actualGraph_filling_two_comparison_spheres
#print axioms EMClassification.Tod4.actualGraph_filling_lapse_price_from_same_gap