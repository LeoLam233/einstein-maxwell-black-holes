import integration_tod3.RestActualNativeVanishingFactorCalculus

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
universe u

def restNativeInnerFirstCartesian : List Ix3→(SpaceModel→ℝ)→SpaceModel→ℝ
  | [],f=>f
  | a::as,f=>restNativeInnerFirstCartesian as (graphDir (endUnitAxis a) f)

theorem rest_actual_native_inner_first_reads_reversed
    (ds : List Ix3) (f : SpaceModel→ℝ) :
    restNativeInnerFirstCartesian ds f=restTrueCartesianIterated ds.reverse f := by
  induction ds generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [restNativeInnerFirstCartesian,List.reverse_cons,restTrueCartesianIterated_append_one,ih]

def restActualCartesianArrayBound {I : Type*} (u : I→SpaceModel→ℝ)
    (x : SpaceModel) (n : ℕ) (M : ℝ) : Prop :=
  ∀ i (ds : List Ix3),ds.length≤n→|restTrueCartesianIterated ds (u i) x|≤M

theorem rest_actual_native_augment_reuses_one_more_true_Cartesian_jet
    {I : Type*} (u : I→SpaceModel→ℝ) (x : SpaceModel) (n : ℕ) (M : ℝ)
    (J : restActualCartesianArrayBound u x (n+1) M) :
    restActualCartesianArrayBound (restNativeAugment u) x n M := by
  intro i ds hn
  cases i with
  | inl k => exact J k ds (hn.trans (Nat.le_succ _))
  | inr ak =>
    change |restTrueCartesianIterated ds (graphDir (endUnitAxis ak.1) (u ak.2)) x|≤M
    rw [←restTrueCartesianIterated_append_one]
    apply J ak.2
    simpa only [List.length_append,List.length_singleton,Nat.add_le_add_iff_right] using hn

theorem rest_actual_two_flat_zero_factor_spatial_derivative_product :
    ∀ (ds : List Ix3) (I : Type u) [Fintype I] (P : RestFiniteNativeSystem I)
      (f g : (I→ℝ)→ℝ),ContDiffOn ℝ ∞ f P.domain→ContDiffOn ℝ ∞ g P.domain→f 0=0→g 0=0→
      ∃ ε>0,∃ K≥0,∀ (U : Set SpaceModel) (u : I→SpaceModel→ℝ),
        RestFiniteNativeSolution P U u→∀ x∈U,∀ (M : ℝ),0≤M→M≤ε→
        restActualCartesianArrayBound u x ds.length M→
        |restNativeInnerFirstCartesian ds (fun y=>f (restNativeValue u y)*g (restNativeValue u y)) x|≤K*M^2 := by
  intro ds
  induction ds with
  | nil =>
    intro I _ P f g F G f0 g0
    obtain ⟨α,a0,A,A0,Aq⟩ := rest_actual_zero_factor_from_finite_zeroth_bound P.domain P.openDomain P.zeroDomain f F f0
    obtain ⟨β,b0,B,B0,Bq⟩ := rest_actual_zero_factor_from_finite_zeroth_bound P.domain P.openDomain P.zeroDomain g G g0
    refine ⟨min α β,lt_min a0 b0,A*B,mul_nonneg A0 B0,?_⟩
    intro U u _ x _ M M0 Mb W
    have z (i : I) : |restNativeValue u x i|≤M := W i [] le_rfl
    change |f (restNativeValue u x)*g (restNativeValue u x)|≤_
    rw [abs_mul]
    calc
      _≤(A*M)*(B*M) := mul_le_mul (Aq _ M M0 (Mb.trans (min_le_left _ _)) z)
        (Bq _ M M0 (Mb.trans (min_le_right _ _)) z) (abs_nonneg _) (mul_nonneg A0 M0)
      _=_ := by ring
  | cons a ds ih =>
    intro I _ P f g F G f0 g0
    let F₀ := fun Z=>f (restNativeAugmentReadOld Z)
    let G₀ := fun Z=>g (restNativeAugmentReadOld Z)
    let F₁ := fun Z=>fderiv ℝ f (restNativeAugmentReadOld Z) (restNativeAugmentReadDerivative Z a)
    let G₁ := fun Z=>fderiv ℝ g (restNativeAugmentReadOld Z) (restNativeAugmentReadDerivative Z a)
    have f₀ : F₀ 0=0 := f0
    have g₀ : G₀ 0=0 := g0
    have f₁ : F₁ 0=0 := by
      change fderiv ℝ f 0 (0:I→ℝ)=0
      exact map_zero _
    have g₁ : G₁ 0=0 := by
      change fderiv ℝ g 0 (0:I→ℝ)=0
      exact map_zero _
    have sF₀ : ContDiffOn ℝ ∞ F₀ P.augment.domain := restNativeOldState_preserves_smooth P.domain f F
    have sG₀ : ContDiffOn ℝ ∞ G₀ P.augment.domain := restNativeOldState_preserves_smooth P.domain g G
    have sF₁ : ContDiffOn ℝ ∞ F₁ P.augment.domain :=
      restNativeStateDerivative_smooth_at_actual_augmentation P.domain P.openDomain f F a
    have sG₁ : ContDiffOn ℝ ∞ G₁ P.augment.domain :=
      restNativeStateDerivative_smooth_at_actual_augmentation P.domain P.openDomain g G a
    obtain ⟨α,a0,A,A0,Q₁⟩ := ih _ P.augment F₁ G₀ sF₁ sG₀ f₁ g₀
    obtain ⟨β,b0,B,B0,Q₂⟩ := ih _ P.augment F₀ G₁ sF₀ sG₁ f₀ g₁
    refine ⟨min α β,lt_min a0 b0,A+B,add_nonneg A0 B0,?_⟩
    intro U u S x hx M M0 Mb W
    let v := restNativeAugment u
    let w := restNativeValue v
    let h₁ := fun x=>F₁ (w x)*G₀ (w x)
    let h₂ := fun x=>F₀ (w x)*G₁ (w x)
    have wS : ContDiffOn ℝ ∞ w U := rest_actual_native_state_read_smooth_on U v S.augment.smooth
    have wdom : MapsTo w U P.augment.domain := fun x hx=>S.augment.sameValues x hx
    have sh₁ : ContDiffOn ℝ ∞ h₁ U := (sF₁.comp wS wdom).mul (sG₀.comp wS wdom)
    have sh₂ : ContDiffOn ℝ ∞ h₂ U := (sF₀.comp wS wdom).mul (sG₁.comp wS wdom)
    have E : EqOn (graphDir (endUnitAxis a)
        (fun y=>f (restNativeValue u y)*g (restNativeValue u y))) (fun y=>h₁ y+h₂ y) U := by
      intro y hy
      have valueS := rest_actual_native_state_read_smooth_on U u S.smooth
      have fS := F.comp valueS (fun x hx=>S.sameValues x hx)
      have gS := G.comp valueS (fun x hx=>S.sameValues x hx)
      have df := ((fS y hy).contDiffAt (S.openPhysical.mem_nhds hy)).differentiableAt (by simp)
      have dg := ((gS y hy).contDiffAt (S.openPhysical.mem_nhds hy)).differentiableAt (by simp)
      have fp := rest_actual_directional_native_factor_on_augmented_state U S.openPhysical u S.smooth
        P.domain P.openDomain f F (fun x hx=>S.sameValues x hx) a hy
      have gp := rest_actual_directional_native_factor_on_augmented_state U S.openPhysical u S.smooth
        P.domain P.openDomain g G (fun x hx=>S.sameValues x hx) a hy
      change graphDir (endUnitAxis a) (f ∘ restNativeValue u) y=F₁ (w y) at fp
      change graphDir (endUnitAxis a) (g ∘ restNativeValue u) y=G₁ (w y) at gp
      have R : graphDir (endUnitAxis a) (fun y=>f (restNativeValue u y)*g (restNativeValue u y)) y=
          g (restNativeValue u y)*graphDir (endUnitAxis a) (f ∘ restNativeValue u) y+
          f (restNativeValue u y)*graphDir (endUnitAxis a) (g ∘ restNativeValue u) y := by
        unfold graphDir
        have R := (df.hasFDerivAt.mul dg.hasFDerivAt).fderiv
        change fderiv ℝ (fun q=>f (restNativeValue u q)*g (restNativeValue u q)) y=_ at R
        rw [R]
        simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply]
        ring
      rw [R,fp,gp]
      change G₀ (w y)*F₁ (w y)+F₀ (w y)*G₁ (w y)=h₁ y+h₂ y
      unfold h₁ h₂
      ring
    have J := rest_actual_native_augment_reuses_one_more_true_Cartesian_jet u x ds.length M W
    have B₁ := Q₁ U v S.augment x hx M M0 (Mb.trans (min_le_left _ _)) J
    have B₂ := Q₂ U v S.augment x hx M M0 (Mb.trans (min_le_right _ _)) J
    rw [rest_actual_native_inner_first_reads_reversed] at B₁ B₂
    change |restNativeInnerFirstCartesian ds (graphDir (endUnitAxis a)
      (fun y=>f (restNativeValue u y)*g (restNativeValue u y))) x|≤_
    rw [rest_actual_native_inner_first_reads_reversed,
      rest_actual_repeated_Cartesian_congr_open U S.openPhysical _ _ E ds.reverse hx,
      rest_actual_repeated_Cartesian_add_open U S.openPhysical h₁ h₂ sh₁ sh₂ ds.reverse hx]
    exact ((abs_add_le ..).trans (add_le_add B₁ B₂)).trans_eq (by ring)

#print axioms rest_actual_native_augment_reuses_one_more_true_Cartesian_jet
#print axioms rest_actual_two_flat_zero_factor_spatial_derivative_product
end
end EMClassification.Tod3.RestHarmonic
