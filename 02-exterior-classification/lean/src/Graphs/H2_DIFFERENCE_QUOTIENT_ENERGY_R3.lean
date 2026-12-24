import TOD4_GRAPH_ACTUAL_WEAK_DIFFERENCE_QUOTIENT_R2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

/-! The exact L² difference-quotient charge in C30R's H² interior
argument. The production integral uses the same actual translations
of the true gradient and no loss of a derivative on the source. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal ContDiff
noncomputable section

def graphUnitIntervalMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

theorem graphUnitIntervalMeasure_probability : IsProbabilityMeasure graphUnitIntervalMeasure := by
  constructor
  simp [graphUnitIntervalMeasure,Real.volume_Ioc]

theorem actualGraphDifferenceQuotient_JensenOne
    (f : ℝ→ℝ) (hF : Integrable f graphUnitIntervalMeasure)
    (hF₂ : Integrable (fun x=>f x^2) graphUnitIntervalMeasure) :
    (∫ x,f x ∂graphUnitIntervalMeasure)^2 ≤
      ∫ x,f x^2 ∂graphUnitIntervalMeasure := by
  let ν := graphUnitIntervalMeasure
  let _ : IsProbabilityMeasure ν := graphUnitIntervalMeasure_probability
  let m := ∫ x,f x ∂ν
  have hV : (∫ x,(f x-m)^2 ∂ν)= (∫ x,f x^2 ∂ν)-m^2 := by
    let A : ℝ→ℝ := fun x=>f x^2
    let B : ℝ→ℝ := fun x=>2*m*f x
    let C : ℝ→ℝ := fun _=>m^2
    have hA : Integrable A ν := hF₂
    have hB : Integrable B ν := hF.const_mul (2*m)
    have hC : Integrable C ν := integrable_const _
    have hc : (fun x => (f x-m)^2) = A-B+C := by
      funext x
      change (f x-m)^2=f x^2-2*m*f x+m^2
      ring
    rw [hc]
    have hplus : (∫ x,(A-B+C) x ∂ν)=(∫ x,(A-B) x ∂ν)+(∫ x,C x ∂ν) :=
      integral_add (hA.sub hB) hC
    have hminus : (∫ x,(A-B) x ∂ν)=(∫ x,A x ∂ν)-(∫ x,B x ∂ν) := integral_sub hA hB
    rw [hplus,hminus]
    have h₁ : (∫ x,B x ∂ν)=2*m*m := integral_const_mul _ _
    have h₂ : (∫ x,C x ∂ν)=m^2 := by
      unfold C
      rw [integral_const]
      simp [Measure.real]
    rw [h₁,h₂]
    change (∫ x,f x^2 ∂ν)-2*m*m+m^2=_
    ring
  have hN : 0 ≤ ∫ x,(f x-m)^2 ∂ν := integral_nonneg (fun _=>sq_nonneg _)
  rw [hV] at hN
  exact sub_nonneg.mp hN

def actualGraphDifferenceQuotient (f : SpaceModel→ℝ) (e : SpaceModel) (h : ℝ) (x : SpaceModel) : ℝ :=
  (f (x+h • e)-f x)/h

def actualGraphSlopeAlong (f : SpaceModel→ℝ) (e : SpaceModel) (h : ℝ) (x : SpaceModel) (t : ℝ) : ℝ :=
  fderiv ℝ f (x+(t*h) • e) e

theorem actualGraphDifferenceQuotient_is_average
    (f : SpaceModel→ℝ) (e : SpaceModel) (h : ℝ) (hh : h ≠ 0)
    (hf : ContDiff ℝ (1+1) f) (x : SpaceModel) :
    actualGraphDifferenceQuotient f e h x = ∫ t,actualGraphSlopeAlong f e h x t ∂graphUnitIntervalMeasure := by
  let γ : ℝ→SpaceModel := fun t => x+(t*h) • e
  let L : ℝ→L[ℝ] SpaceModel := (1 : ℝ→L[ℝ]ℝ).smulRight (h • e)
  have hLine (t : ℝ) : HasDerivAt γ (h • e) t := by
    have hd : HasFDerivAt (L : ℝ→SpaceModel) L t := L.hasFDerivAt
    have hz := (hd.const_add x).hasDerivAt
    have he : (fun s : ℝ=>x+L s)=γ := by
      funext s
      simp [L,γ,smul_smul]
    have hL : L 1=h • e := by simp [L]
    change HasDerivAt (fun s : ℝ=>x+L s) (L 1) t at hz
    rw [he,hL] at hz
    exact hz
  have hD (t : ℝ) (_ : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ γ) (h*actualGraphSlopeAlong f e h x t) t := by
    have H := ((hf.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (hLine t))
    simpa only [γ,actualGraphSlopeAlong,map_smul,smul_eq_mul] using H
  have hC : Continuous (actualGraphSlopeAlong f e h x) := by
    have hp : Continuous (fderiv ℝ f) := (hf.fderiv_right (m:=1) (by simp)).continuous
    exact (hp.comp (show Continuous γ by unfold γ;fun_prop)).clm_apply continuous_const
  have hE := intervalIntegral.integral_eq_sub_of_hasDerivAt hD ((hC.const_mul h).intervalIntegrable 0 1)
  have h0 : γ 0=x := by simp [γ]
  have h1 : γ 1=x+h • e := by simp [γ]
  rw [Function.comp_apply,Function.comp_apply,h0,h1,intervalIntegral.integral_const_mul] at hE
  rw [actualGraphDifferenceQuotient,graphUnitIntervalMeasure,←intervalIntegral.integral_of_le zero_le_one]
  exact (div_eq_iff hh).mpr (hE.symm.trans (mul_comm _ _))

theorem actualGraphDifferenceQuotient_L2_charge
    (f : SpaceModel→ℝ) (e : SpaceModel) (h : ℝ) (hh : h ≠ 0)
    (hf : ContDiff ℝ (1+1) f)
    (hJoint : Integrable (fun p : SpaceModel×ℝ => (actualGraphSlopeAlong f e h p.1 p.2)^2)
      (volume.prod graphUnitIntervalMeasure)) :
    (∫ x,(actualGraphDifferenceQuotient f e h x)^2) ≤
      ∫ x,(fderiv ℝ f x e)^2 := by
  let ν := graphUnitIntervalMeasure
  let _ : IsProbabilityMeasure ν := graphUnitIntervalMeasure_probability
  let Q := fun x : SpaceModel => ∫ t,(actualGraphSlopeAlong f e h x t)^2 ∂ν
  have hQ : Integrable Q volume := hJoint.integral_prod_left
  have hBound (x : SpaceModel) : (actualGraphDifferenceQuotient f e h x)^2≤Q x := by
    rw [actualGraphDifferenceQuotient_is_average f e h hh hf x]
    have hC : Continuous (actualGraphSlopeAlong f e h x) := by
      have hp : Continuous (fderiv ℝ f) := (hf.fderiv_right (m:=1) (by simp)).continuous
      exact (hp.comp (show Continuous (fun t : ℝ=>x+(t*h) • e) by fun_prop)).clm_apply continuous_const
    have hU : Integrable (actualGraphSlopeAlong f e h x) ν :=
      ((hC.intervalIntegrable 0 1).1)
    have hU₂ : Integrable (fun t=>(actualGraphSlopeAlong f e h x t)^2) ν :=
      ((hC.pow 2).intervalIntegrable 0 1).1
    exact actualGraphDifferenceQuotient_JensenOne _ hU hU₂
  have hc : Continuous (fun x => (actualGraphDifferenceQuotient f e h x)^2) := by
    unfold actualGraphDifferenceQuotient
    have := hf.continuous
    fun_prop
  have hMon : Integrable (fun x => (actualGraphDifferenceQuotient f e h x)^2) volume :=
    hQ.mono' hc.aestronglyMeasurable (Eventually.of_forall (fun x => by simpa using hBound x))
  have hSwap : (∫ x,Q x)=∫ t,(∫ x,(actualGraphSlopeAlong f e h x t)^2) ∂ν := by
    rw [show (∫ x,Q x) = ∫ p : SpaceModel×ℝ,
      (actualGraphSlopeAlong f e h p.1 p.2)^2 ∂volume.prod ν from (integral_prod _ hJoint).symm]
    exact integral_prod_symm _ hJoint
  calc
    _ ≤ ∫ x,Q x := integral_mono hMon hQ hBound
    _ = _ := by
      rw [hSwap]
      have he (t : ℝ) : (∫ x,(actualGraphSlopeAlong f e h x t)^2) = ∫ x,(fderiv ℝ f x e)^2 := by
        unfold actualGraphSlopeAlong
        have hf := integral_add_right_eq_self (μ:=(volume : Measure SpaceModel))
          (fun x : SpaceModel => (fderiv ℝ f x e)^2) ((t*h) • e)
        exact hf
      simp_rw [he]
      rw [integral_const]
      simp [Measure.real]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphDifferenceQuotient_JensenOne
#print axioms EMClassification.Tod4.actualGraphDifferenceQuotient_is_average
#print axioms EMClassification.Tod4.actualGraphDifferenceQuotient_L2_charge