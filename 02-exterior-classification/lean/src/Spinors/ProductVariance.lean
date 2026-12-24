import integration_tod3.SpinCubeProjections
import integration_tod3.SpinActualCubeVariance
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact integration of the three-axis path over a product
probability cube. The middle leg uses new x and old z; neither a
same-endpoint diagonal nor a spurious conditional volume is used. -/
namespace EMClassification.Tod3.SpinCompactness
open MeasureTheory Set
noncomputable section

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable (μ : Measure X) (ν : Measure Y) (κ : Measure Z)
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]

abbrev C3 := (X×Y)×Z
abbrev C6 := (C3 (X:=X) (Y:=Y) (Z:=Z))×(C3 (X:=X) (Y:=Y) (Z:=Z))

theorem first_axis_product_margin :
    MeasurePreserving (fun p : C6 (X:=X) (Y:=Y) (Z:=Z)=>(p.1.1.2,p.1.2))
      ((cubeProbability μ ν κ).prod (cubeProbability μ ν κ)) (ν.prod κ) := by
  let C := cubeProbability μ ν κ
  have h1 : MeasurePreserving (Prod.fst : C3×C3→C3) (C.prod C) C := measurePreserving_fst
  have h2 : MeasurePreserving (Prod.snd : X×Y→Y) (μ.prod ν) ν := measurePreserving_snd
  have h3 : MeasurePreserving (Prod.map Prod.snd id : ((X×Y)×Z)→Y×Z) C (ν.prod κ) :=
    h2.prod (MeasurePreserving.id _)
  exact h3.comp h1

theorem last_axis_product_margin :
    MeasurePreserving (fun p : C6 (X:=X) (Y:=Y) (Z:=Z)=>p.2.1)
      ((cubeProbability μ ν κ).prod (cubeProbability μ ν κ)) (μ.prod ν) := by
  let C := cubeProbability μ ν κ
  have h1 : MeasurePreserving (Prod.snd : C3×C3→C3) (C.prod C) C := measurePreserving_snd
  have h2 : MeasurePreserving (Prod.fst : (X×Y)×Z→X×Y) C (μ.prod ν) := measurePreserving_fst
  exact h2.comp h1

theorem actual_cube_variance_product_budget
    (f : C3 (X:=X) (Y:=Y) (Z:=Z)→ℝ) (fa : Y×Z→ℝ) (fb : Z×X→ℝ) (fc : X×Y→ℝ)
    (k : ℝ)
    (hf : Integrable f (cubeProbability μ ν κ))
    (hf₂ : Integrable (fun x=>f x^2) (cubeProbability μ ν κ))
    (hPair : Integrable (fun p : C6 (X:=X) (Y:=Y) (Z:=Z)=>(f p.1-f p.2)^2)
      ((cubeProbability μ ν κ).prod (cubeProbability μ ν κ)))
    (ha : Integrable fa (ν.prod κ)) (hb : Integrable fb (κ.prod μ)) (hc : Integrable fc (μ.prod ν))
    (hPath : ∀ᵐ p ∂(cubeProbability μ ν κ).prod (cubeProbability μ ν κ),
      (f p.1-f p.2)^2≤k*(fa (p.1.1.2,p.1.2)+fb (p.1.2,p.2.1.1)+fc p.2.1)) :
    (∫ x,(f x-(∫ y,f y ∂cubeProbability μ ν κ))^2 ∂cubeProbability μ ν κ) ≤
      k/2*((∫ p,fa p ∂ν.prod κ)+(∫ p,fb p ∂κ.prod μ)+(∫ p,fc p ∂μ.prod ν)) := by
  let C := cubeProbability μ ν κ
  have hA := first_axis_product_margin μ ν κ
  have hB := actual_mixed_two_point_projection μ ν κ
  have hC := last_axis_product_margin μ ν κ
  have iA := hA.integrable_comp_of_integrable ha
  have iB := hB.integrable_comp_of_integrable hb
  have iC := hC.integrable_comp_of_integrable hc
  have eA : (∫ p,fa (p.1.1.2,p.1.2) ∂C.prod C)=(∫ p,fa p ∂ν.prod κ) := by
    rw [←hA.map_eq]
    exact (integral_map hA.measurable.aemeasurable (hA.map_eq.symm ▸ ha.aestronglyMeasurable)).symm
  have eB : (∫ p,fb (p.1.2,p.2.1.1) ∂C.prod C)=(∫ p,fb p ∂κ.prod μ) := by
    rw [←hB.map_eq]
    exact (integral_map hB.measurable.aemeasurable (hB.map_eq.symm ▸ hb.aestronglyMeasurable)).symm
  have eC : (∫ p,fc p.2.1 ∂C.prod C)=(∫ p,fc p ∂μ.prod ν) := by
    rw [←hC.map_eq]
    exact (integral_map hC.measurable.aemeasurable (hC.map_eq.symm ▸ hc.aestronglyMeasurable)).symm
  have hm : C.real univ=1 := by simp [C,Measure.real]
  have hv := actual_centered_average_variance (μ:=C) (show 0<C.real univ by rw [hm]; exact zero_lt_one) hf hf₂
  simp only [hm,div_one,mul_one] at hv
  rw [hv,←integral_prod _ hPair]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  change Integrable (fun p : C6=>fa (p.1.1.2,p.1.2)) (C.prod C) at iA
  change Integrable (fun p : C6=>fb (p.1.2,p.2.1.1)) (C.prod C) at iB
  change Integrable (fun p : C6=>fc p.2.1) (C.prod C) at iC
  have bound : (∫ p : C6,(f p.1-f p.2)^2 ∂C.prod C) ≤
      ∫ p : C6,k*(fa (p.1.1.2,p.1.2)+fb (p.1.2,p.2.1.1)+fc p.2.1) ∂C.prod C :=
    integral_mono_ae hPair (((iA.add iB).add iC).const_mul k) hPath
  have W1 := integral_add (iA.add iB) iC
  have W2 := integral_add iA iB
  change (∫ p : C6,fa (p.1.1.2,p.1.2)+fb (p.1.2,p.2.1.1)+fc p.2.1 ∂C.prod C)=
    (∫ p : C6,fa (p.1.1.2,p.1.2)+fb (p.1.2,p.2.1.1) ∂C.prod C)+(∫ p : C6,fc p.2.1 ∂C.prod C) at W1
  rw [integral_const_mul,W1,W2,eA,eB,eC] at bound
  have eq : k/2*((∫ p,fa p ∂ν.prod κ)+(∫ p,fb p ∂κ.prod μ)+(∫ p,fc p ∂μ.prod ν))*2 =
      k*((∫ p,fa p ∂ν.prod κ)+(∫ p,fb p ∂κ.prod μ)+(∫ p,fc p ∂μ.prod ν)) := by ring
  rw [eq]
  exact bound

#print axioms first_axis_product_margin
#print axioms last_axis_product_margin
#print axioms actual_cube_variance_product_budget
end
end EMClassification.Tod3.SpinCompactness

