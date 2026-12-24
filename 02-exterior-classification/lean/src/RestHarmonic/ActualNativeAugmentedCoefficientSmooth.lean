import integration_tod3.RestActualNativeAugmentedBilinear

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restNativeOldStateLinear {I : Type*} [Fintype I] :
    (RestNativeAugmented I→ℝ)→L[ℝ](I→ℝ) :=
  ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (Sum.inl i))

def restNativeNewStateLinear {I : Type*} [Fintype I] (d : Ix3) :
    (RestNativeAugmented I→ℝ)→L[ℝ](I→ℝ) :=
  ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (Sum.inr (d,i)))

def restNativeAugmentedCoefficientDomain {I : Type*} [Fintype I]
    (Ω : Set (I→ℝ)) : Set (RestNativeAugmented I→ℝ) :=
  restNativeOldStateLinear ⁻¹' Ω

theorem restNativeAugmentedCoefficientDomain_isOpen {I : Type*} [Fintype I]
    (Ω : Set (I→ℝ)) (O : IsOpen Ω) :
    IsOpen (restNativeAugmentedCoefficientDomain Ω) :=
  O.preimage restNativeOldStateLinear.continuous

theorem restNativeOldState_preserves_smooth {I : Type*} [Fintype I]
    (Ω : Set (I→ℝ)) (f : (I→ℝ)→ℝ) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (fun Z=>f (restNativeAugmentReadOld Z)) (restNativeAugmentedCoefficientDomain Ω) :=
  show ContDiffOn ℝ ∞ (fun Z=>f (restNativeOldStateLinear (I:=I) Z)) _ from
    hf.comp (restNativeOldStateLinear (I:=I)).contDiff.contDiffOn (fun _ h=>h)

theorem restNativeStateDerivative_smooth_at_actual_augmentation
    {I : Type*} [Fintype I] (Ω : Set (I→ℝ)) (O : IsOpen Ω)
    (f : (I→ℝ)→ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (d : Ix3) :
    ContDiffOn ℝ ∞ (fun Z=>fderiv ℝ f (restNativeAugmentReadOld Z)
      (restNativeAugmentReadDerivative Z d)) (restNativeAugmentedCoefficientDomain Ω) := by
  have H : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := by
    intro Y hY
    exact (((hf Y hY).contDiffAt (O.mem_nhds hY)).fderiv_right (m:=∞) (by simp)).contDiffWithinAt
  have F := H.comp restNativeOldStateLinear.contDiff.contDiffOn
    (show MapsTo restNativeOldStateLinear (restNativeAugmentedCoefficientDomain Ω) Ω from fun _ h=>h)
  change ContDiffOn ℝ ∞ (fun Z=>fderiv ℝ f (restNativeOldStateLinear (I:=I) Z)
    (restNativeNewStateLinear d Z)) _
  exact F.clm_apply (restNativeNewStateLinear (I:=I) d).contDiff.contDiffOn

theorem restNativeStateDerivative_fixed_first_jet_smooth
    {I : Type*} [Fintype I] (Ω : Set (I→ℝ)) (O : IsOpen Ω)
    (f : (I→ℝ)→ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (v : I→ℝ) :
    ContDiffOn ℝ ∞ (fun Z=>fderiv ℝ f (restNativeAugmentReadOld Z) v)
      (restNativeAugmentedCoefficientDomain Ω) := by
  have H : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := by
    intro Y hY
    exact (((hf Y hY).contDiffAt (O.mem_nhds hY)).fderiv_right (m:=∞) (by simp)).contDiffWithinAt
  have F := H.comp restNativeOldStateLinear.contDiff.contDiffOn
    (show MapsTo restNativeOldStateLinear (restNativeAugmentedCoefficientDomain Ω) Ω from fun _ h=>h)
  exact F.clm_apply contDiffOn_const

theorem rest_actual_augmented_bilinear_smooth_in_same_zeroth_jets
    {I : Type*} [Fintype I] (Ω : Set (I→ℝ)) (O : IsOpen Ω)
    (A : (I→ℝ)→Matrix Ix3 Ix3 ℝ) (C : (I→ℝ)→I→RestNativeJet I→RestNativeJet I→ℝ)
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun V=>A V i j) Ω)
    (hC : ∀ k p q,ContDiffOn ℝ ∞ (fun V=>C V k p q) Ω)
    (k : RestNativeAugmented I) (P Q : RestNativeJetValues (RestNativeAugmented I)) :
    ContDiffOn ℝ ∞ (fun Z=>restNativeAugmentedBilinear A C Z k P Q)
      (restNativeAugmentedCoefficientDomain Ω) := by
  unfold restNativeAugmentedBilinear
  cases k with
  | inl i =>
    simp only [Sum.elim_inl,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,rest_native_first_product_reads]
    exact ContDiffOn.sum (fun p _=>ContDiffOn.sum (fun q _=>
      (restNativeOldState_preserves_smooth Ω _ (hC i p q)).mul contDiffOn_const))
  | inr di =>
    simp only [Sum.elim_inr,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,rest_native_first_product_reads]
    have D (p q : RestNativeJet I) :=
      (restNativeStateDerivative_smooth_at_actual_augmentation Ω O _ (hC di.2 p q) di.1).mul
        (contDiffOn_const (c:=P (restNativeLiftOldJet p)*Q (restNativeLiftOldJet q)))
    have E (a b : Ix3) :=
      (restNativeStateDerivative_fixed_first_jet_smooth Ω O _ (hA a b)
        (restNativeDerivativeRead di.1 P)).mul
          (contDiffOn_const (c:=Q (a,Sum.inr (b,di.2))))
    apply ContDiffOn.sub
    · apply ContDiffOn.add
      · apply ContDiffOn.add
        · exact ContDiffOn.sum (fun p _=>ContDiffOn.sum (fun q _=>D p q))
        · exact ContDiffOn.sum (fun p _=>ContDiffOn.sum (fun q _=>
            (restNativeOldState_preserves_smooth Ω _ (hC di.2 p q)).mul contDiffOn_const))
      · exact ContDiffOn.sum (fun p _=>ContDiffOn.sum (fun q _=>
          (restNativeOldState_preserves_smooth Ω _ (hC di.2 p q)).mul contDiffOn_const))
    · exact ContDiffOn.sum (fun a _=>ContDiffOn.sum (fun b _=>E a b))

#print axioms restNativeStateDerivative_smooth_at_actual_augmentation
#print axioms rest_actual_augmented_bilinear_smooth_in_same_zeroth_jets
end
end EMClassification.Tod3.RestHarmonic
