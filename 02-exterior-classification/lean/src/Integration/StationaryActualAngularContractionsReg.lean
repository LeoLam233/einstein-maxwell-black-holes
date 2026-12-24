import integration_tod3.StationaryActualAngularRicci

/-! Ordinary chart regularity pays the local C/E and B
differentiability used in the genuine angular Ricci identity.
The finite tensor contractions are the production definitions. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped ContDiff BigOperators
noncomputable section

theorem actual_chartPartial_of_C2 (f : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hf : ContDiffAt ℝ 2 f x) (d : I) :
    DifferentiableAt ℝ (fun y=>chartPartial f y d) x := by
  have H : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m:=1) (by decide)
  let A : (SpaceTimeModel→L[ℝ] ℝ)→L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eAxis d)
  exact A.differentiableAt.comp x (H.differentiableAt one_ne_zero)

theorem actual_angular_contractions_chartReg
    (g : Cov2) (ζ : SpaceTimeModel→Cov) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (gD : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) x)
    (qD : ∀ i j,DifferentiableAt ℝ (fun y=>((g y)⁻¹) i j) x)
    (ΓD : ∀ a i j,DifferentiableAt ℝ (fun y=>christoffel g y a i j) x)
    (ζS : ∀ i,ContDiffAt ℝ 2 (fun y=>ζ y i) x) (σS : ContDiffAt ℝ 2 σ x) :
    (∀ i j,DifferentiableAt ℝ (fun y=>writtenZetaExterior ζ y i j) x) ∧
    (∀ i j,DifferentiableAt ℝ (fun y=>writtenZetaSymmetricGrad g ζ y i j) x) ∧
    (∀ a i j,DifferentiableAt ℝ (fun y=>stationaryCField g ζ y a i j) x) ∧
    (∀ a i j,DifferentiableAt ℝ (fun y=>stationaryEField g σ y a i j) x) := by
  have dz (i : I) : DifferentiableAt ℝ (fun y=>ζ y i) x := (ζS i).differentiableAt (by decide)
  have dP (i j : I) : DifferentiableAt ℝ (fun y=>chartOnePartial ζ y i j) x :=
    actual_chartPartial_of_C2 _ x (ζS j) i
  have dB (i j : I) : DifferentiableAt ℝ (fun y=>writtenZetaExterior ζ y i j) x := (dP i j).sub (dP j i)
  have first (i j : I) : DifferentiableAt ℝ (fun y=>writtenZetaGrad g ζ y i j) x := by
    unfold writtenZetaGrad covDOne writtenGamma
    exact (dP i j).sub (DifferentiableAt.fun_sum (fun k (_ : k∈Finset.univ)=>(ΓD k i j).mul (dz k)))
  have sym (i j : I) : DifferentiableAt ℝ (fun y=>writtenZetaSymmetricGrad g ζ y i j) x := by
    unfold writtenZetaSymmetricGrad halfsym
    simp only [div_eq_mul_inv]
    exact ((first i j).add (first j i)).mul (differentiableAt_const ((2:ℝ)⁻¹))
  have mix (i j : I) : DifferentiableAt ℝ (fun y=>actualMixedForm g (writtenZetaExterior ζ) y i j) x := by
    unfold actualMixedForm
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact DifferentiableAt.fun_sum (fun k (_ : k∈Finset.univ)=>(qD i k).mul (dB j k))
  have ds (i : I) : DifferentiableAt ℝ (fun y=>scalarOne σ y i) x := actual_chartPartial_of_C2 σ x σS i
  have raise (i : I) : DifferentiableAt ℝ (fun y=>scalarGradRaised g σ y i) x := by
    unfold scalarGradRaised
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum (fun k (_ : k∈Finset.univ)=>(qD i k).mul (ds k))
  refine ⟨dB,sym,fun a b c=>?_,fun a b c=>?_⟩
  · unfold stationaryCField mixedShape vectorTensorSlot endomorphismOneSlot
    exact ((((differentiableAt_const _).mul (sym b c)).add ((ΓD a b 0).mul (dz c))).add
      ((ΓD a c 0).mul (dz b))).add ((((mix a b).mul (gD 0 c)).add ((mix a c).mul (gD 0 b))).mul (differentiableAt_const ((2:ℝ)⁻¹)))
  · unfold stationaryEField
    exact
      ((((differentiableAt_const _).mul (ds c)).add ((differentiableAt_const _).mul (ds b))).sub
        ((raise a).mul (gD b c))).mul (differentiableAt_const ((2:ℝ)⁻¹))

#print axioms actual_chartPartial_of_C2
#print axioms actual_angular_contractions_chartReg
end
end EMClassification.Tod3.StationaryRicci

