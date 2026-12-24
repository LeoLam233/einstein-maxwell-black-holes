import integration_tod3.SpinLebesgueCubeProb

/-! Original Euclidean three-dimensional mesh cell, with the same
Lebesgue coordinate measures in every factor and genuine squared
partial derivatives. This is the actual scalar Poincaré consumption
for the normalized spinor compactness argument. -/
namespace EMClassification.Tod3.SpinCompactness
open MeasureTheory Set
noncomputable section

theorem cube_actual_cell_in_Icc (a b c d e g : ℝ)
    (ab : a<b) (cd : c<d) (eg : e<g) :
    ∀ᵐ p ∂cubeProbability (intervalCellProb a b) (intervalCellProb c d) (intervalCellProb e g),
      p.1.1∈Icc a b ∧ p.1.2∈Icc c d ∧ p.2∈Icc e g := by
  let μ := intervalCellProb a b
  let ν := intervalCellProb c d
  let κ := intervalCellProb e g
  have : IsProbabilityMeasure μ := actual_intervalCell_isProbability ab
  have : IsProbabilityMeasure ν := actual_intervalCell_isProbability cd
  have : IsProbabilityMeasure κ := actual_intervalCell_isProbability eg
  let C := cubeProbability μ ν κ
  have hA : MeasurePreserving (Prod.fst : (ℝ×ℝ)×ℝ→ℝ×ℝ) C (μ.prod ν) := measurePreserving_fst
  have hB : MeasurePreserving (Prod.snd : (ℝ×ℝ)×ℝ→ℝ) C κ := measurePreserving_snd
  have h₀ : MeasurePreserving (Prod.fst : ℝ×ℝ→ℝ) (μ.prod ν) μ := measurePreserving_fst
  have h₁ : MeasurePreserving (Prod.snd : ℝ×ℝ→ℝ) (μ.prod ν) ν := measurePreserving_snd
  have hx := (h₀.comp hA).quasiMeasurePreserving.ae (actual_intervalCell_ae (a:=a) (b:=b))
  have hy := (h₁.comp hA).quasiMeasurePreserving.ae (actual_intervalCell_ae (a:=c) (b:=d))
  have hz := hB.quasiMeasurePreserving.ae (actual_intervalCell_ae (a:=e) (b:=g))
  filter_upwards [hx,hy,hz] with p hpx hpy hpz
  exact ⟨hpx,hpy,hpz⟩

theorem actual_cube_Lebesgue_cell_variance (a c e h : ℝ) (h0 : 0<h)
    (f fx fy fz : ℝ→ℝ→ℝ→ℝ)
    (cx : ∀ y z,Continuous (fun t=>fx t y z))
    (cy : ∀ x z,Continuous (fun t=>fy x t z))
    (cz : ∀ x y,Continuous (fun t=>fz x y t))
    (dx : ∀ x y z,HasDerivAt (fun t=>f t y z) (fx x y z) x)
    (dy : ∀ x y z,HasDerivAt (fun t=>f x t z) (fy x y z) y)
    (dz : ∀ x y z,HasDerivAt (fun t=>f x y t) (fz x y z) z) :
    let μ := intervalCellProb a (a+h)
    let ν := intervalCellProb c (c+h)
    let κ := intervalCellProb e (e+h)
    let C := cubeProbability μ ν κ
    let F := fun p : (ℝ×ℝ)×ℝ=>f p.1.1 p.1.2 p.2
    let Fa := fun p : ℝ×ℝ=>∫ t,(fx t p.1 p.2)^2 ∂μ
    let Fb := fun p : ℝ×ℝ=>∫ t,(fy p.2 t p.1)^2 ∂ν
    let Fc := fun p : ℝ×ℝ=>∫ t,(fz p.1 p.2 t)^2 ∂κ
    Integrable F C → Integrable (fun p=>F p^2) C →
    Integrable (fun p : ((ℝ×ℝ)×ℝ)×((ℝ×ℝ)×ℝ)=>(F p.1-F p.2)^2) (C.prod C) →
    Integrable Fa (ν.prod κ) → Integrable Fb (κ.prod μ) → Integrable Fc (μ.prod ν) →
    (∫ p,(F p-(∫ r,F r ∂C))^2 ∂C) ≤
      (3/2)*h^2*((∫ q,Fa q ∂ν.prod κ)+(∫ q,Fb q ∂κ.prod μ)+(∫ q,Fc q ∂μ.prod ν)) := by
  dsimp only
  intro hf hsq hp ha hb hc
  let μ := intervalCellProb a (a+h)
  let ν := intervalCellProb c (c+h)
  let κ := intervalCellProb e (e+h)
  let C := cubeProbability μ ν κ
  let F := fun p : (ℝ×ℝ)×ℝ=>f p.1.1 p.1.2 p.2
  let Fa := fun p : ℝ×ℝ=>∫ t,(fx t p.1 p.2)^2 ∂μ
  let Fb := fun p : ℝ×ℝ=>∫ t,(fy p.2 t p.1)^2 ∂ν
  let Fc := fun p : ℝ×ℝ=>∫ t,(fz p.1 p.2 t)^2 ∂κ
  have hA : a<a+h := lt_add_of_pos_right _ h0
  have hB : c<c+h := lt_add_of_pos_right _ h0
  have hC : e<e+h := lt_add_of_pos_right _ h0
  have : IsProbabilityMeasure μ := actual_intervalCell_isProbability hA
  have : IsProbabilityMeasure ν := actual_intervalCell_isProbability hB
  have : IsProbabilityMeasure κ := actual_intervalCell_isProbability hC
  have Ha : MeasurePreserving (Prod.fst : ((ℝ×ℝ)×ℝ)×((ℝ×ℝ)×ℝ)→(ℝ×ℝ)×ℝ) (C.prod C) C :=
    measurePreserving_fst
  have Hb : MeasurePreserving (Prod.snd : ((ℝ×ℝ)×ℝ)×((ℝ×ℝ)×ℝ)→(ℝ×ℝ)×ℝ) (C.prod C) C :=
    measurePreserving_snd
  have ae₁ := Ha.quasiMeasurePreserving.ae (cube_actual_cell_in_Icc a (a+h) c (c+h) e (e+h) hA hB hC)
  have ae₂ := Hb.quasiMeasurePreserving.ae (cube_actual_cell_in_Icc a (a+h) c (c+h) e (e+h) hA hB hC)
  have path : ∀ᵐ p ∂C.prod C,
      (F p.1-F p.2)^2 ≤ 3*h^2*(Fa (p.1.1.2,p.1.2)+Fb (p.1.2,p.2.1.1)+Fc p.2.1) := by
    filter_upwards [ae₁,ae₂] with p h₁ h₂
    have Q := actual_three_axis_two_point_difference cx cy cz dx dy dz
      h₁.1 h₂.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2
    rw [actual_intervalCell_consumption hA,actual_intervalCell_consumption hB,
      actual_intervalCell_consumption hC,add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left] at Q
    change (F p.1-F p.2)^2≤3*(h^2*Fa (p.1.1.2,p.1.2)+h^2*Fb (p.1.2,p.2.1.1)+h^2*Fc p.2.1) at Q
    simpa only [mul_add,mul_assoc] using Q
  have H := actual_cube_variance_product_budget μ ν κ F Fa Fb Fc (3*h^2) hf hsq hp ha hb hc path
  convert H using 1
  ring

#print axioms cube_actual_cell_in_Icc
#print axioms actual_cube_Lebesgue_cell_variance
end
end EMClassification.Tod3.SpinCompactness

