import integration_tod3.SpinActualScalarSystemAugmentAt

/-! Every finite word of true derivatives is constructed by finitely
many repetitions of the same augmented elliptic system on shrinking
neighborhoods of the same physical point. Previously labelled actual
functions are retained exactly when passing to a new augmented system. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

universe u

abbrev FiniteAxisWord (n : ℕ) := {w : List (Fin 3) // w.length≤n}

structure ActualFiniteScalarJets (ι : Type u) (Ω : Opens CubePoint)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (n : ℕ) (u₀ : ι→CubePoint→ℝ) where
  species : Type u
  finite : Fintype species
  system : @ActualScalarDivergenceSystem species finite Ω A
  label : FiniteAxisWord n→ι→species
  base : ∀ a,system.u (label ⟨[],by simp⟩ a)=u₀ a
  derivative : ∀ (w : List (Fin 3)) (i : Fin 3) (hw : w.length<n) (a : ι),
    TestedWeakDerivative cubeLebesgue Ω (cubeCoordinate i)
      (system.u (label ⟨w,hw.le⟩ a))
      (system.u (label ⟨i::w,Nat.succ_le_of_lt hw⟩ a))

def extendFiniteJetLabels {ι J : Type*} {n : ℕ} (old : FiniteAxisWord n→ι→J)
    (w : FiniteAxisWord (n+1)) (a : ι) : ScalarGradientSpecies J :=
  if h : w.1.length≤n then .inl (old ⟨w.1,h⟩ a)
  else
    match hv : w.1 with
    | [] => False.elim (h (by simp [hv]))
    | i::l => .inr (i,old ⟨l,by
        have P := w.2
        rw [hv,List.length_cons] at P
        omega⟩ a)

theorem extendFiniteJetLabels_old {ι J : Type*} {n : ℕ} (old : FiniteAxisWord n→ι→J)
    (w : List (Fin 3)) (h : w.length≤n) (a : ι) :
    extendFiniteJetLabels old ⟨w,h.trans (Nat.le_succ n)⟩ a=.inl (old ⟨w,h⟩ a) := by
  simp [extendFiniteJetLabels,h]

theorem extendFiniteJetLabels_new {ι J : Type*} {n : ℕ} (old : FiniteAxisWord n→ι→J)
    (w : List (Fin 3)) (i : Fin 3) (h : w.length=n) (a : ι) :
    extendFiniteJetLabels old ⟨i::w,by simp [h]⟩ a=.inr (i,old ⟨w,h.le⟩ a) := by
  simp [extendFiniteJetLabels,h]

set_option maxHeartbeats 1800000 in
theorem actual_finite_scalar_jets_at {ι : Type u} [Fintype ι]
    (Ω : Opens CubePoint) (x : CubePoint) (xΩ : x∈Ω) (ΩQ : (Ω : Set CubePoint)⊆actualOpenUnitCube)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sA : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (κ : ℝ) (κ₀ : 0<κ)
    (ell : ∀ y∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (S : ActualScalarDivergenceSystem ι Ω A) (n : ℕ) :
    ∃ U : Opens CubePoint,x∈U ∧ (U : Set CubePoint)⊆Ω ∧
      Nonempty (ActualFiniteScalarJets ι U A n S.u) := by
  induction n with
  | zero =>
    refine ⟨Ω,xΩ,Subset.rfl,⟨⟨ι,inferInstance,S,fun _ a=>a,fun _=>rfl,?_⟩⟩⟩
    exact fun _ _ h _=>False.elim (Nat.not_lt_zero _ h)
  | succ n IH =>
    obtain ⟨U,xU,UΩ,⟨J⟩⟩ := IH
    let _ := J.finite
    obtain ⟨W,xW,WU,g,d,T,rT⟩ := actual_scalar_system_augment_at U x xU (UΩ.trans ΩQ)
      A hA (fun y hy=>sA y (UΩ hy)) κ κ₀ (fun y hy=>ell y (UΩ hy)) J.system
    let l := extendFiniteJetLabels J.label
    refine ⟨W,xW,WU.trans UΩ,⟨⟨ScalarGradientSpecies J.species,inferInstance,T,l,?_,?_⟩⟩⟩
    · intro a
      rw [rT,show l ⟨[],by simp⟩ a=.inl (J.label ⟨[],by simp⟩ a)
        from extendFiniteJetLabels_old J.label [] (by simp) a]
      exact J.base a
    · intro w i hw a
      have h₀ : w.length≤n := Nat.le_of_lt_succ hw
      have e₀ : l ⟨w,hw.le⟩ a=.inl (J.label ⟨w,h₀⟩ a) :=
        extendFiniteJetLabels_old J.label w h₀ a
      rw [rT,e₀]
      by_cases h₁ : (i::w).length≤n
      · have e₁ : l ⟨i::w,Nat.succ_le_of_lt hw⟩ a=.inl (J.label ⟨i::w,h₁⟩ a) :=
          extendFiniteJetLabels_old J.label (i::w) h₁ a
        rw [e₁]
        exact tested_weak_derivative_restrict_open WU (cubeCoordinate i)
          (J.derivative w i (by simp only [List.length_cons] at h₁; omega) a)
      · have k : w.length=n := by simp only [List.length_cons] at h₁; omega
        have e₁ : l ⟨i::w,Nat.succ_le_of_lt hw⟩ a=.inr (i,J.label ⟨w,h₀⟩ a) :=
          extendFiniteJetLabels_new J.label w i k a
        rw [e₁]
        exact d i (J.label ⟨w,h₀⟩ a)

#print axioms extendFiniteJetLabels_new
#print axioms actual_finite_scalar_jets_at
end
end EMClassification.Tod3.SpinWeak
