import integration_tod3.RestActualHigherQuadraticDifferentiation

/-! Augmentation by actual spatial derivatives. On the same
normalized chart, if A(U):D²U = B(U)[DU,DU], the added
components D_d U still satisfy a system on the same A,
quadratic in first jets of the larger state. Derivatives of
the old state themselves are now zeroth-order entries. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

abbrev RestNativeJet (I : Type*) := Ix3×I
abbrev RestNativeAugmented (I : Type*) := Sum I (RestNativeJet I)

def restNativeValue {I : Type*} (u : I→SpaceModel→ℝ) (x : SpaceModel) : I→ℝ :=
  fun i=>u i x

def restNativeFirst {I : Type*} (u : I→SpaceModel→ℝ) (p : RestNativeJet I) (x : SpaceModel) : ℝ :=
  graphDir (endUnitAxis p.1) (u p.2) x

def restNativeAugment {I : Type*} (u : I→SpaceModel→ℝ)
    (k : RestNativeAugmented I) : SpaceModel→ℝ :=
  Sum.elim u (restNativeFirst u) k

def restNativeAugmentReadOld {I : Type*} (U : RestNativeAugmented I→ℝ) : I→ℝ :=
  fun i=>U (Sum.inl i)

def restNativeAugmentReadDerivative {I : Type*} (U : RestNativeAugmented I→ℝ) (d : Ix3) : I→ℝ :=
  fun i=>U (Sum.inr (d,i))

def restNativeLiftOldJet {I : Type*} (p : RestNativeJet I) : RestNativeJet (RestNativeAugmented I) :=
  (p.1,Sum.inl p.2)

def restNativeLiftNextJet {I : Type*} (d : Ix3) (p : RestNativeJet I) :
    RestNativeJet (RestNativeAugmented I) :=
  (p.1,Sum.inr (d,p.2))

def restNativeAugmentedQuadratic {I : Type*} [Fintype I]
    (A : (I→ℝ)→Matrix Ix3 Ix3 ℝ)
    (C : (I→ℝ)→I→RestNativeJet I→RestNativeJet I→ℝ)
    (Z : RestNativeAugmented I→ℝ) (P : RestNativeJet (RestNativeAugmented I)→ℝ)
    (k : RestNativeAugmented I) : ℝ :=
  let U := restNativeAugmentReadOld Z
  let o := fun p=>P (restNativeLiftOldJet p)
  Sum.elim
    (fun i=>∑ p,∑ q,C U i p q*o p*o q)
    (fun di=>
      let d := di.1
      let i := di.2
      let n := fun p=>P (restNativeLiftNextJet d p)
      let dU := restNativeAugmentReadDerivative Z d
      (∑ p,∑ q,fderiv ℝ (fun V=>C V i p q) U dU*o p*o q)+
      (∑ p,∑ q,C U i p q*n p*o q)+
      (∑ p,∑ q,C U i p q*o p*n q)-
      ∑ a : Ix3,∑ b : Ix3,
        fderiv ℝ (fun V=>A V a b) U (fun j=>o (d,j))*P (a,Sum.inr (b,i)))
    k

theorem rest_actual_native_augmented_first_reads
    {I : Type*} (u : I→SpaceModel→ℝ) (Ω : Set SpaceModel) (O : IsOpen Ω)
    (hu : ∀ i,ContDiffOn ℝ ∞ (u i) Ω)
    (x : SpaceModel) (hx : x∈Ω) (d : Ix3) (p : RestNativeJet I) :
    graphDir (endUnitAxis d) (restNativeFirst u p) x=
      restNativeFirst (restNativeAugment u) (restNativeLiftNextJet d p) x := by
  exact rest_actual_graphHessian_symmetric_at (u p.2) x
    (((hu p.2 x hx).contDiffAt (O.mem_nhds hx)).of_le (by simp)) d p.1

theorem rest_actual_original_spatial_system_augments_homogeneously
    {I : Type*} [Fintype I]
    (u : I→SpaceModel→ℝ) (Ω : Set SpaceModel) (O : IsOpen Ω)
    (hu : ∀ i,ContDiffOn ℝ ∞ (u i) Ω)
    (A : (I→ℝ)→Matrix Ix3 Ix3 ℝ)
    (C : (I→ℝ)→I→RestNativeJet I→RestNativeJet I→ℝ)
    (x : SpaceModel) (hx : x∈Ω)
    (hA : ∀ a b,DifferentiableAt ℝ (fun V=>A V a b) (restNativeValue u x))
    (hC : ∀ k p q,DifferentiableAt ℝ (fun V=>C V k p q) (restNativeValue u x))
    (Eq : ∀ y∈Ω,∀ k,
      (∑ a : Ix3,∑ b : Ix3,A (restNativeValue u y) a b*graphCoreHessian (u k) y a b)=
        ∑ p,∑ q,C (restNativeValue u y) k p q*restNativeFirst u p y*restNativeFirst u q y)
    (k : RestNativeAugmented I) :
    let v := restNativeAugment u
    (∑ a : Ix3,∑ b : Ix3,A (restNativeValue u x) a b*graphCoreHessian (v k) x a b)=
      restNativeAugmentedQuadratic A C (restNativeValue v x) (fun p=>restNativeFirst v p x) k := by
  let v := restNativeAugment u
  let Z := restNativeValue v x
  let P := fun p=>restNativeFirst v p x
  let Y := restNativeValue u x
  have h₀ (j : I) : DifferentiableAt ℝ (u j) x :=
    ((hu j x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have hU : DifferentiableAt ℝ (restNativeValue u) x := by
    change DifferentiableAt ℝ (fun y j=>u j y) x
    exact (hasFDerivAt_pi.mpr (fun j=>(h₀ j).hasFDerivAt)).differentiableAt
  cases k with
  | inl i => exact Eq x hx i
  | inr di =>
    rcases di with ⟨d,k⟩
    let e := endUnitAxis d
    let a := fun y=>A (restNativeValue u y)
    let c := fun p q y=>C (restNativeValue u y) k p q
    let w := restNativeFirst u
    have ha (i j : Ix3) : DifferentiableAt ℝ (fun y=>a y i j) x :=
      (hA i j).comp x hU
    have hc (p q : RestNativeJet I) : DifferentiableAt ℝ (c p q) x :=
      (hC k p q).comp x hU
    have hw (p : RestNativeJet I) : DifferentiableAt ℝ (w p) x :=
      ((rest_actual_axis_ContDiffOn_all Ω O (u p.2) (hu p.2) p.1 x hx).contDiffAt
        (O.mem_nhds hx)).differentiableAt (by simp)
    have dA (i j : Ix3) : graphDir e (fun y=>a y i j) x=
        fderiv ℝ (fun V=>A V i j) Y (restNativeAugmentReadDerivative Z d) :=
      rest_actual_state_composition_derivative u _ x e h₀ (hA i j)
    have dC (p q : RestNativeJet I) : graphDir e (c p q) x=
        fderiv ℝ (fun V=>C V k p q) Y (restNativeAugmentReadDerivative Z d) :=
      rest_actual_state_composition_derivative u _ x e h₀ (hC k p q)
    have dW (p : RestNativeJet I) : graphDir e (w p) x=P (restNativeLiftNextJet d p) :=
      rest_actual_native_augmented_first_reads u Ω O hu x hx d p
    have dH (a b : Ix3) : graphCoreHessian (u k) x a b=P (a,Sum.inr (b,k)) := rfl
    have hD :=
      rest_actual_differentiate_spatial_principal_with_same_Hessian a (u k) Ω O (hu k) x hx ha d
    have hQ := rest_actual_differentiate_true_quadratic_source c w x e hc hw
    have E : (fun y=>∑ i : Ix3,∑ j : Ix3,a y i j*graphCoreHessian (u k) y i j)=ᶠ[𝓝 x]
      (fun y=>∑ p,∑ q,c p q y*w p y*w q y) := (O.eventually_mem hx).mono (fun y hy=>Eq y hy k)
    have H := congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D e) E.fderiv_eq
    change graphDir e (fun y=>∑ i : Ix3,∑ j : Ix3,a y i j*graphCoreHessian (u k) y i j) x=
      graphDir e (fun y=>∑ p,∑ q,c p q y*w p y*w q y) x at H
    rw [hD,hQ] at H
    have J₀ : (∑ i : Ix3,∑ j : Ix3,graphDir e (fun y=>a y i j) x*graphCoreHessian (u k) x i j)=
        ∑ i : Ix3,∑ j : Ix3,fderiv ℝ (fun V=>A V i j) Y
          (restNativeAugmentReadDerivative Z d)*P (i,Sum.inr (j,k)) :=
      Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>congrArg₂ (·*·) (dA i j) (dH i j)))
    have J₁ : (∑ p,∑ q,graphDir e (c p q) x*w p x*w q x)=
        ∑ p,∑ q,fderiv ℝ (fun V=>C V k p q) Y (restNativeAugmentReadDerivative Z d)*w p x*w q x :=
      Finset.sum_congr rfl (fun p _=>Finset.sum_congr rfl (fun q _=>congrArg (fun t=>t*w p x*w q x) (dC p q)))
    have J₂ : (∑ p,∑ q,c p q x*graphDir e (w p) x*w q x)=
        ∑ p,∑ q,c p q x*P (restNativeLiftNextJet d p)*w q x :=
      Finset.sum_congr rfl (fun p _=>Finset.sum_congr rfl (fun q _=>congrArg (fun t=>c p q x*t*w q x) (dW p)))
    have J₃ : (∑ p,∑ q,c p q x*w p x*graphDir e (w q) x)=
        ∑ p,∑ q,c p q x*w p x*P (restNativeLiftNextJet d q) :=
      Finset.sum_congr rfl (fun p _=>Finset.sum_congr rfl (fun q _=>congrArg (fun t=>c p q x*w p x*t) (dW q)))
    have HE := (congrArg₂ (·+·) J₀ (rfl : (∑ i : Ix3,∑ j : Ix3,a x i j*graphCoreHessian (graphDir e (u k)) x i j) = _)).symm.trans
      (H.trans (congrArg₂ (·+·) (congrArg₂ (·+·) J₁ J₂) J₃))
    have J : (∑ i : Ix3,∑ j : Ix3,a x i j*graphCoreHessian (graphDir e (u k)) x i j)=
        (∑ p,∑ q,fderiv ℝ (fun V=>C V k p q) Y (restNativeAugmentReadDerivative Z d)*w p x*w q x)+
        (∑ p,∑ q,c p q x*P (restNativeLiftNextJet d p)*w q x)+
        (∑ p,∑ q,c p q x*w p x*P (restNativeLiftNextJet d q))-
        ∑ i : Ix3,∑ j : Ix3,fderiv ℝ (fun V=>A V i j) Y
          (restNativeAugmentReadDerivative Z d)*P (i,Sum.inr (j,k)) := by linarith only [HE]
    exact J

#print axioms rest_actual_native_augmented_first_reads
#print axioms rest_actual_original_spatial_system_augments_homogeneously
end
end EMClassification.Tod3.RestHarmonic