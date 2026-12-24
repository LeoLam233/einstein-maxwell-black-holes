import integration_tod3.RestActualFiniteCoefficientUniform
import integration_tod3.RestActualNativeAugmentedCoefficientSmooth
import integration_tod3.RestActualRepeatedCartesianAffine

/-! A finite native system is closed under exact augmentation and
actual physical dilations. Both operations preserve the principal
matrix read by the zeroth-order original components. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

structure RestFiniteNativeSystem (I : Type*) [Fintype I] where
  domain : Set (I→ℝ)
  openDomain : IsOpen domain
  zeroDomain : (0 : I→ℝ)∈domain
  principal : (I→ℝ)→Matrix Ix3 Ix3 ℝ
  source : (I→ℝ)→I→RestNativeJet I→RestNativeJet I→ℝ
  principalSmooth : ∀ a b,ContDiffOn ℝ ∞ (fun Z=>principal Z a b) domain
  sourceSmooth : ∀ i p q,ContDiffOn ℝ ∞ (fun Z=>source Z i p q) domain
  flatPrincipal : ∀ a b,principal 0 a b=(if a=b then 1 else 0)

structure RestFiniteNativeSolution {I : Type*} [Fintype I]
    (P : RestFiniteNativeSystem I) (U : Set SpaceModel) (u : I→SpaceModel→ℝ) : Prop where
  openPhysical : IsOpen U
  smooth : ∀ i,ContDiffOn ℝ ∞ (u i) U
  sameValues : ∀ x∈U,restNativeValue u x∈P.domain
  sameSymmetry : ∀ x∈U,∀ a b,P.principal (restNativeValue u x) a b=P.principal (restNativeValue u x) b a
  equation : ∀ x∈U,∀ i,
    (∑ a : Ix3,∑ b : Ix3,P.principal (restNativeValue u x) a b*graphCoreHessian (u i) x a b)=
      ∑ p,∑ q,P.source (restNativeValue u x) i p q*restNativeFirst u p x*restNativeFirst u q x

def RestFiniteNativeSystem.augment {I : Type*} [Fintype I]
    (P : RestFiniteNativeSystem I) : RestFiniteNativeSystem (RestNativeAugmented I) where
  domain := restNativeAugmentedCoefficientDomain P.domain
  openDomain := restNativeAugmentedCoefficientDomain_isOpen P.domain P.openDomain
  zeroDomain := P.zeroDomain
  principal := fun Z=>P.principal (restNativeAugmentReadOld Z)
  source := fun Z i p q=>restNativeAugmentedBilinear P.principal P.source Z i (restNativeSingle p) (restNativeSingle q)
  principalSmooth := fun a b=>restNativeOldState_preserves_smooth P.domain _ (P.principalSmooth a b)
  sourceSmooth := fun i p q=>rest_actual_augmented_bilinear_smooth_in_same_zeroth_jets
    P.domain P.openDomain P.principal P.source P.principalSmooth P.sourceSmooth i (restNativeSingle p) (restNativeSingle q)
  flatPrincipal := P.flatPrincipal

theorem RestFiniteNativeSolution.augment {I : Type*} [Fintype I]
    {P : RestFiniteNativeSystem I} {U : Set SpaceModel} {u : I→SpaceModel→ℝ}
    (H : RestFiniteNativeSolution P U u) :
    RestFiniteNativeSolution P.augment U (restNativeAugment u) := by
  refine ⟨H.openPhysical,?_,fun x hx=>H.sameValues x hx,fun x hx=>H.sameSymmetry x hx,?_⟩
  · intro i
    cases i with
    | inl j => exact H.smooth j
    | inr p => exact rest_actual_ordinary_direction_smooth_on_open U H.openPhysical _ (H.smooth p.2) p.1
  · intro x hx i
    have ha (a b : Ix3) : DifferentiableAt ℝ (fun V=>P.principal V a b) (restNativeValue u x) :=
      (((P.principalSmooth a b) _ (H.sameValues x hx)).contDiffAt
        (P.openDomain.mem_nhds (H.sameValues x hx))).differentiableAt (by simp)
    have hc (i : I) (p q : RestNativeJet I) :
        DifferentiableAt ℝ (fun V=>P.source V i p q) (restNativeValue u x) :=
      (((P.sourceSmooth i p q) _ (H.sameValues x hx)).contDiffAt
        (P.openDomain.mem_nhds (H.sameValues x hx))).differentiableAt (by simp)
    let v := restNativeAugment u
    let Z := restNativeValue v x
    let D := fun j=>restNativeFirst v j x
    have E := rest_actual_original_spatial_system_augments_homogeneously u U H.openPhysical H.smooth
      P.principal P.source x hx ha hc H.equation i
    exact E.trans ((rest_actual_augmented_source_is_bilinear_in_new_first_jet P.principal P.source Z D i).symm.trans
      (rest_actual_bilinear_finite_coordinate_read (restNativeAugmentedBilinear P.principal P.source Z i) D D))

theorem RestFiniteNativeSolution.physical_affine {I : Type*} [Fintype I]
    {P : RestFiniteNativeSystem I} {U : Set SpaceModel} {u : I→SpaceModel→ℝ}
    (H : RestFiniteNativeSolution P U u) (W : Set SpaceModel) (O : IsOpen W)
    (z : SpaceModel) (ρ : ℝ) (hmap : MapsTo (restScaledAnnularMap z ρ) W U) :
    RestFiniteNativeSolution P W (fun i=>restUncenteredAnnularScalar (u i) z ρ) := by
  let φ := restScaledAnnularMap z ρ
  let f := fun i=>restUncenteredAnnularScalar (u i) z ρ
  refine ⟨O,fun i=>(H.smooth i).comp (rest_actual_scaled_annular_map_contDiff z ρ).contDiffOn hmap,
    fun x hx=>H.sameValues (φ x) (hmap hx),fun x hx=>H.sameSymmetry (φ x) (hmap hx),?_⟩
  intro x hx i
  have xU : φ x∈U := hmap hx
  have smooth (j : I) (y : SpaceModel) (hy : y∈U) : ContDiffAt ℝ ∞ (u j) y :=
    (H.smooth j y hy).contDiffAt (H.openPhysical.mem_nhds hy)
  have jets (p : RestNativeJet I) : restNativeFirst f p x=ρ*restNativeFirst u p (φ x) :=
    rest_actual_uncentered_annular_direction (u p.2) z x _ ρ
      ((smooth p.2 _ xU).differentiableAt (by simp))
  have Hess (a b : Ix3) : graphCoreHessian (f i) x a b=ρ^2*graphCoreHessian (u i) (φ x) a b :=
    rest_actual_uncentered_annular_Hessian (u i) z x ρ ((smooth i _ xU).of_le (by simp))
      ((H.openPhysical.eventually_mem xU).mono (fun y hy=>(smooth i y hy).differentiableAt (by simp))) a b
  have E := H.equation (φ x) xU i
  change (∑ a : Ix3,∑ b : Ix3,P.principal (restNativeValue u (φ x)) a b*graphCoreHessian (f i) x a b)=
    ∑ p,∑ q,P.source (restNativeValue u (φ x)) i p q*restNativeFirst f p x*restNativeFirst f q x
  calc
    _=ρ^2*(∑ a : Ix3,∑ b : Ix3,P.principal (restNativeValue u (φ x)) a b*graphCoreHessian (u i) (φ x) a b) := by
      simp_rw [Hess]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))
    _=ρ^2*(∑ p,∑ q,P.source (restNativeValue u (φ x)) i p q*restNativeFirst u p (φ x)*restNativeFirst u q (φ x)) :=
      congrArg (fun t=>ρ^2*t) E
    _=_ := by
      simp_rw [jets]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _=>Finset.sum_congr rfl (fun q _=>by ring))

#print axioms RestFiniteNativeSolution.augment
#print axioms RestFiniteNativeSolution.physical_affine
end
end EMClassification.Tod3.RestHarmonic
