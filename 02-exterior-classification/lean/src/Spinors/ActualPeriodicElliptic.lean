import integration_tod3.SpinActualEllipticExtension
import integration_tod3.SpinActualSmoothPeriodization

/-! Place the same scalar principal coefficient in a genuine
smooth periodic cell. There are no hidden seam regularity
or ellipticity hypotheses: the previously constructed
identity collar is preserved by periodization. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function TopologicalSpace SpinCompactness
open scoped ContDiff
noncomputable section

def actualPeriodicElliptic (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ) (χ : CubePoint→ℝ)
    (i j : Fin 3) : CubePoint→ℝ :=
  actualCubePeriodized T (extendedScalarElliptic A χ i j)

theorem actual_periodic_elliptic_extension
    {Ω : Opens CubePoint} (T δ : ℝ) (hT : 0<T) (hδ : 0<δ) (dT : δ<T)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (χ : CubePoint→ℝ)
    (hA : ∀ i j,ContDiffOn ℝ ∞ (A i j) Ω)
    (sym : ∀ x∈Ω,∀ i j,A i j x=A j i x)
    (hχ : SmoothLocalTest Ω χ) (pχ : ∀ x,0≤χ x) (qχ : ∀ x,χ x≤1)
    (core : tsupport χ⊆periodInnerCell T δ)
    (κ : ℝ) (hκ : 0<κ)
    (ell : ∀ x∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v) :
    let P := actualPeriodicElliptic T A χ
    (∀ i j,ContDiff ℝ ∞ (P i j)) ∧
    (∀ i j k x,P i j (x+T • cubeCoordinate k)=P i j x) ∧
    (∀ x i j,P i j x=P j i x) ∧
    0<min κ 1 ∧
    (∀ x v,(min κ 1)*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>P i j x) v) ∧
    (∀ x∈cubeCell 0 0 0 T,χ x=1→∀ i j,P i j x=A i j x) := by
  obtain ⟨smooth,rs,C,E,_⟩ := actual_scalar_elliptic_extension A χ hA sym hχ pχ qχ κ hκ ell
  refine ⟨fun i j=>?_,fun i j k x=>?_,fun x i j=>?_,C,fun x v=>?_,fun x hx hx₁ i j=>?_⟩
  · exact actualCubePeriodized_smooth T δ hT hδ dT _ (smooth i j) (chartIdentityCoefficient i j)
      (fun x _ h=>extended_scalar_elliptic_outside A χ x
        (image_eq_zero_of_notMem_tsupport (fun Y=>h (core Y))) i j)
  · exact actualCubePeriodized_axis_periods T hT _ k x
  · exact rs (cubePeriodRepack T x) i j
  · exact E (cubePeriodRepack T x) v
  · unfold actualPeriodicElliptic
    rw [actualCubePeriodized_reads T hT _ x hx,extended_scalar_elliptic_read_original A χ x hx₁]

#print axioms actual_periodic_elliptic_extension
end
end EMClassification.Tod3.SpinWeak
