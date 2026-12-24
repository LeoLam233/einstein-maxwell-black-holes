import integration_tod3.SpinActualDivergenceWeakBootstrapping
import integration_tod3.SpinActualWeakCoefficientProducts

/-! The scalar-principal finite system underlying the physical
Dirac square. To differentiate once, append all true coordinate
weak derivatives to the same finite list of unknowns; the new
terms remain smooth linear rows with the same principal A. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

def actualScalarRow {ι : Type*} [Fintype ι]
    (C : ι→CubePoint→ℝ) (u : ι→CubePoint→ℝ) (x : CubePoint) : ℝ :=
  ∑ j,C j x*u j x

theorem actualScalarRow_memLp {ι : Type*} [Fintype ι] {Ω : Opens CubePoint}
    (hΩ : (Ω : Set CubePoint)⊆actualOpenUnitCube)
    (C u : ι→CubePoint→ℝ) (hC : ∀ i,Continuous (C i))
    (hU : ∀ i,MemLp (u i) 2 (cubeLebesgue.restrict Ω)) :
    MemLp (actualScalarRow C u) 2 (cubeLebesgue.restrict Ω) :=
  true_L2_finset_sum Finset.univ (fun i x=>C i x*u i x)
    (fun i _=>cell_continuous_mul_memLp hΩ (C i) (u i) (hC i) (hU i))

structure ActualScalarDivergenceSystem (ι : Type*) [Fintype ι]
    (Ω : Opens CubePoint) (A : Fin 3→Fin 3→CubePoint→ℝ) where
  u : ι→CubePoint→ℝ
  Z : ι→ι→CubePoint→ℝ
  F : Fin 3→ι→ι→CubePoint→ℝ
  mu : ∀ i,MemLp (u i) 2 (cubeLebesgue.restrict Ω)
  zSmooth : ∀ i j,ContDiff ℝ ∞ (Z i j)
  fSmooth : ∀ k i j,ContDiff ℝ ∞ (F k i j)
  equation : ∀ i,weakChartDivergenceEquation cubeLebesgue Ω A (u i)
    (actualScalarRow (Z i) u) (fun k=>actualScalarRow (F k i) u)

abbrev ScalarGradientSpecies (ι : Type*) := ι ⊕ (Fin 3×ι)

def augmentScalarState {ι : Type*} (u : ι→CubePoint→ℝ)
    (g : Fin 3→ι→CubePoint→ℝ) : ScalarGradientSpecies ι→CubePoint→ℝ :=
  Sum.elim u (fun p=>g p.1 p.2)

def augmentScalarZero {ι : Type*} (Z : ι→ι→CubePoint→ℝ) :
    ScalarGradientSpecies ι→ScalarGradientSpecies ι→CubePoint→ℝ
  | .inl a,.inl b => Z a b
  | _,_ => 0

def augmentScalarFlux {ι : Type*} [DecidableEq ι]
    (A : Fin 3→Fin 3→CubePoint→ℝ) (Z : ι→ι→CubePoint→ℝ)
    (F : Fin 3→ι→ι→CubePoint→ℝ) (j : Fin 3) :
    ScalarGradientSpecies ι→ScalarGradientSpecies ι→CubePoint→ℝ
  | .inl a,.inl b => F j a b
  | .inl _,.inr _ => 0
  | .inr (k,a),.inl b => fun x=>(if j=k then -Z a b x else 0)+realAxisD k (F j a b) x
  | .inr (k,a),.inr (l,b) => fun x=>(if l=k then F j a b x else 0)+
      (if b=a then realAxisD k (A l j) x else 0)

theorem actual_augmented_zero_smooth {ι : Type*}
    (Z : ι→ι→CubePoint→ℝ) (hZ : ∀ i j,ContDiff ℝ ∞ (Z i j))
    (a b : ScalarGradientSpecies ι) : ContDiff ℝ ∞ (augmentScalarZero Z a b) := by
  cases a <;> cases b
  · exact hZ _ _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

theorem actual_augmented_flux_smooth {ι : Type*} [DecidableEq ι]
    (A : Fin 3→Fin 3→CubePoint→ℝ) (Z : ι→ι→CubePoint→ℝ)
    (F : Fin 3→ι→ι→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (hZ : ∀ i j,ContDiff ℝ ∞ (Z i j)) (hF : ∀ k i j,ContDiff ℝ ∞ (F k i j))
    (j : Fin 3) (a b : ScalarGradientSpecies ι) :
    ContDiff ℝ ∞ (augmentScalarFlux A Z F j a b) := by
  rcases a with a|⟨k,a⟩ <;> rcases b with b|⟨l,b⟩
  · exact hF _ _ _
  · exact contDiff_const
  · change ContDiff ℝ ∞ (fun x=>(if j=k then -Z a b x else 0)+realAxisD k (F j a b) x)
    apply ContDiff.add _ (smooth_chartDirectional (hF j a b) _)
    by_cases E : j=k
    · simpa only [E,ite_true] using (hZ a b).neg
    · simpa only [E,ite_false] using (contDiff_const : ContDiff ℝ ∞ (fun _ : CubePoint=>(0:ℝ)))
  · change ContDiff ℝ ∞ (fun x=>(if l=k then F j a b x else 0)+
      (if b=a then realAxisD k (A l j) x else 0))
    apply ContDiff.add
    · by_cases E : l=k
      · simpa only [E,ite_true] using hF j a b
      · simpa only [E,ite_false] using (contDiff_const : ContDiff ℝ ∞ (fun _ : CubePoint=>(0:ℝ)))
    · by_cases E : b=a
      · simpa only [E,ite_true] using smooth_chartDirectional (hA l j) (cubeCoordinate k)
      · simpa only [E,ite_false] using (contDiff_const : ContDiff ℝ ∞ (fun _ : CubePoint=>(0:ℝ)))

theorem actualAugmentedScalarRow_inl {ι : Type*} [Fintype ι]
    (C : ι→ι→CubePoint→ℝ) (u : ι→CubePoint→ℝ) (g : Fin 3→ι→CubePoint→ℝ) (a : ι) :
    actualScalarRow (augmentScalarZero C (.inl a)) (augmentScalarState u g)=actualScalarRow (C a) u := by
  funext x
  simp [actualScalarRow,Fintype.sum_sum_type,augmentScalarZero,augmentScalarState]

theorem actualAugmentedScalarZero_inr {ι : Type*} [Fintype ι]
    (Z : ι→ι→CubePoint→ℝ) (u : ι→CubePoint→ℝ) (g : Fin 3→ι→CubePoint→ℝ) (k : Fin 3) (a : ι) :
    actualScalarRow (augmentScalarZero Z (.inr (k,a))) (augmentScalarState u g)=0 := by
  funext x
  simp [actualScalarRow,augmentScalarZero]

theorem actualAugmentedScalarFlux_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 3→Fin 3→CubePoint→ℝ) (Z : ι→ι→CubePoint→ℝ)
    (F : Fin 3→ι→ι→CubePoint→ℝ) (u : ι→CubePoint→ℝ) (g : Fin 3→ι→CubePoint→ℝ)
    (j : Fin 3) (a : ι) :
    actualScalarRow (augmentScalarFlux A Z F j (.inl a)) (augmentScalarState u g)=actualScalarRow (F j a) u := by
  funext x
  simp [actualScalarRow,Fintype.sum_sum_type,augmentScalarFlux,augmentScalarState]

def scalarAugmentedFluxDerivativeRow {ι : Type*} [Fintype ι]
    (F : Fin 3→ι→ι→CubePoint→ℝ) (u : ι→CubePoint→ℝ) (g : Fin 3→ι→CubePoint→ℝ)
    (k j : Fin 3) (a : ι) (x : CubePoint) : ℝ :=
  ∑ b,(realAxisD k (F j a b) x*u b x+F j a b x*g k b x)

set_option maxHeartbeats 950000 in
theorem actualAugmentedScalarFlux_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 3→Fin 3→CubePoint→ℝ) (Z : ι→ι→CubePoint→ℝ)
    (F : Fin 3→ι→ι→CubePoint→ℝ) (u : ι→CubePoint→ℝ) (g : Fin 3→ι→CubePoint→ℝ)
    (k j : Fin 3) (a : ι) :
    actualScalarRow (augmentScalarFlux A Z F j (.inr (k,a))) (augmentScalarState u g) =
      differentiatedWeakDivergenceFlux A (actualScalarRow (Z a) u)
        (fun i=>g i a) (fun l=>scalarAugmentedFluxDerivativeRow F u g k l a) k j := by
  funext x
  rw [actualScalarRow,Fintype.sum_sum_type]
  simp only [augmentScalarFlux,augmentScalarState,Sum.elim_inl,Sum.elim_inr,
    differentiatedWeakDivergenceFlux,scalarAugmentedFluxDerivativeRow,actualScalarRow,
    Fintype.sum_prod_type,add_mul,Finset.sum_add_distrib]
  have F₁ (l : Fin 3) : (∑ b,(if l=k then F j a b x else 0)*g l b x)=
      if l=k then ∑ b,F j a b x*g k b x else 0 := by
    by_cases h : l=k
    · subst l
      simp
    · simp [h]
  have F₂ (l : Fin 3) : (∑ b,(if b=a then realAxisD k (A l j) x else 0)*g l b x)=
      realAxisD k (A l j) x*g l a x := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have F₃ : (∑ b,(if j=k then -Z a b x else 0)*u b x)=
      if j=k then -(∑ b,Z a b x*u b x) else 0 := by
    by_cases h : j=k
    · simp [h,Finset.sum_neg_distrib]
    · simp [h]
  simp_rw [F₁,F₂,F₃,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

#print axioms actual_augmented_flux_smooth
#print axioms actualAugmentedScalarFlux_inr
end
end EMClassification.Tod3.SpinWeak
