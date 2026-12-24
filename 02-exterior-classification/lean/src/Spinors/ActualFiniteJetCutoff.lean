import integration_tod3.SpinActualWeakCoefficientProducts
import integration_tod3.SpinActualFiniteWeakSmooth

/-! Explicit finite Leibniz expansion for a genuine local L² jet
times one actual compact cutoff. Ordered derivatives are allocated
between the cutoff and the original field, preserving each word's
length and permitting the strict global convolution lemma. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

abbrev AxisWord := List (Fin 3)

def cutoffAxisWord (χ : CubePoint→ℝ) : AxisWord→CubePoint→ℝ
  | []=>χ
  | i::w=>chartDirectional (cubeCoordinate i) (cutoffAxisWord χ w)

theorem cutoffAxisWord_test {Ω : Opens CubePoint} {χ : CubePoint→ℝ}
    (hχ : SmoothLocalTest Ω χ) (w : AxisWord) :
    SmoothLocalTest Ω (cutoffAxisWord χ w) := by
  induction w with
  | nil => exact hχ
  | cons i w H => exact H.directional _

theorem cutoffAxisWord_tsupport (χ : CubePoint→ℝ) (w : AxisWord) :
    tsupport (cutoffAxisWord χ w)⊆tsupport χ := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w H => exact (tsupport_fderiv_apply_subset ℝ (cubeCoordinate i)).trans H

def actualWordSplits : AxisWord→List (AxisWord×AxisWord)
  | []=>[([],[])]
  | i::w=>(actualWordSplits w).map (fun a=>(i::a.1,a.2)) ++
      (actualWordSplits w).map (fun a=>(a.1,i::a.2))

theorem actualWordSplits_length (w : AxisWord) (p : AxisWord×AxisWord)
    (h : p∈actualWordSplits w) : p.1.length+p.2.length=w.length := by
  induction w generalizing p with
  | nil =>
    have Z : p=([],[]) := List.mem_singleton.mp h
    subst p
    rfl
  | cons i w IH =>
    change p∈(actualWordSplits w).map (fun a=>(i::a.1,a.2)) ++
      (actualWordSplits w).map (fun a=>(a.1,i::a.2)) at h
    rcases List.mem_append.mp h with H|H
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp H
      have Q := IH z hz
      simp only [List.length_cons]
      omega
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp H
      have Q := IH z hz
      simp only [List.length_cons]
      omega

def actualLocalizedJet (χ : CubePoint→ℝ) (u : AxisWord→CubePoint→ℝ) (w : AxisWord) (x : CubePoint) : ℝ :=
  ((actualWordSplits w).map (fun p=>cutoffAxisWord χ p.1 x*u p.2 x)).sum

theorem actualLocalizedJet_base (χ : CubePoint→ℝ) (u : AxisWord→CubePoint→ℝ) :
    actualLocalizedJet χ u []=fun x=>χ x*u [] x := by
  funext x
  simp [actualLocalizedJet,actualWordSplits,cutoffAxisWord]

theorem weak_list_row_sum {α : Type*} (S : List α) (u g : α→CubePoint→ℝ)
    (v : CubePoint) (uI : ∀ j∈S,Integrable (u j) cubeLebesgue)
    (gI : ∀ j∈S,Integrable (g j) cubeLebesgue)
    (e : ∀ j∈S,TestedWeakDerivative cubeLebesgue ⊤ v (u j) (g j)) :
    TestedWeakDerivative cubeLebesgue ⊤ v
      (fun x=>(S.map (fun j=>u j x)).sum) (fun x=>(S.map (fun j=>g j x)).sum) := by
  have I (f : α→CubePoint→ℝ) (L : List α) (H : ∀ j∈L,Integrable (f j) cubeLebesgue) :
      Integrable (fun x=>(L.map (fun j=>f j x)).sum) cubeLebesgue := by
    induction L with
    | nil => simp
    | cons a L IH => exact (H a (List.mem_cons_self ..)).add (IH (fun b hb=>H b (List.mem_cons_of_mem a hb)))
  induction S with
  | nil => intro p hp; simp
  | cons a S IH =>
    have U (j : α) (hj : j∈S) := uI j (List.mem_cons_of_mem a hj)
    have G (j : α) (hj : j∈S) := gI j (List.mem_cons_of_mem a hj)
    have H := IH U G (fun b hb=>e b (List.mem_cons_of_mem a hb))
    intro p hp
    simp only [List.map_cons,List.sum_cons,mul_add]
    have t₀ := hp.integrable_mul ((gI a (List.mem_cons_self ..)).locallyIntegrable.locallyIntegrableOn _)
    have t₁ := hp.integrable_mul ((I g S G).locallyIntegrable.locallyIntegrableOn _)
    have t₂ := (hp.directional v).integrable_mul ((uI a (List.mem_cons_self ..)).locallyIntegrable.locallyIntegrableOn _)
    have t₃ := (hp.directional v).integrable_mul ((I u S U).locallyIntegrable.locallyIntegrableOn _)
    rw [integral_add t₀ t₁,integral_add t₂ t₃,e a (List.mem_cons_self ..) p hp,H p hp]
    ring

theorem actual_localized_jet_write
    {Ω : Opens CubePoint} {χ : CubePoint→ℝ} (hχ : SmoothLocalTest Ω χ)
    (n : ℕ) (u : AxisWord→CubePoint→ℝ)
    (L : ∀ w,w.length≤n→LocallyIntegrableOn (u w) Ω cubeLebesgue)
    (E : ∀ i w,w.length<n→TestedWeakDerivative cubeLebesgue Ω (cubeCoordinate i)
      (u w) (u (i::w))) :
    (∀ w,w.length≤n→Integrable (actualLocalizedJet χ u w) cubeLebesgue ∧ HasCompactSupport (actualLocalizedJet χ u w)) ∧
    (∀ i w,w.length<n→TestedWeakDerivative cubeLebesgue ⊤ (cubeCoordinate i)
      (actualLocalizedJet χ u w) (actualLocalizedJet χ u (i::w))) := by
  let a := fun p : AxisWord×AxisWord=>fun x=>cutoffAxisWord χ p.1 x*u p.2 x
  have AL (w : AxisWord) (hw : w.length≤n) (p : AxisWord×AxisWord) (hp : p∈actualWordSplits w) :
      Integrable (a p) cubeLebesgue :=
    (cutoffAxisWord_test hχ p.1).integrable_mul (L p.2 (by have J:=actualWordSplits_length w p hp; omega))
  have iSum (S : List (AxisWord×AxisWord)) (H : ∀ p∈S,Integrable (a p) cubeLebesgue) :
      Integrable (fun x=>(S.map (fun p=>a p x)).sum) cubeLebesgue := by
    induction S with
    | nil => simp
    | cons p S IH =>
      exact (H p (List.mem_cons_self ..)).add (IH (fun q hq=>H q (List.mem_cons_of_mem p hq)))
  have compact (w : AxisWord) : HasCompactSupport (actualLocalizedJet χ u w) := by
    apply hχ.2.1.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra H
    have z (p : AxisWord×AxisWord) : a p x=0 := by
      unfold a
      rw [image_eq_zero_of_notMem_tsupport (fun h=>H (cutoffAxisWord_tsupport χ p.1 h)),zero_mul]
    have J (S : List (AxisWord×AxisWord)) : (S.map (fun p=>a p x)).sum=0 := by
      induction S with
      | nil => rfl
      | cons p S IH => rw [List.map_cons,List.sum_cons,z p,IH,zero_add]
    exact hx (J (actualWordSplits w))
  refine ⟨fun w hw=>⟨iSum _ (AL w hw),compact w⟩,fun i w hw=>?_⟩
  let p' := fun p : AxisWord×AxisWord=>fun x=>
    cutoffAxisWord χ p.1 x*u (i::p.2) x+cutoffAxisWord χ (i::p.1) x*u p.2 x
  have B (p : AxisWord×AxisWord) (hp : p∈actualWordSplits w) := by
    have J := actualWordSplits_length w p hp
    have H : p.2.length<n := by omega
    exact tested_localized_weakDerivative (cubeCoordinate i)
      (L p.2 H.le) (L (i::p.2) (Nat.succ_le_of_lt H)) (cutoffAxisWord_test hχ p.1) (E i p.2 H)
  have e := weak_list_row_sum (actualWordSplits w) a p' (cubeCoordinate i) (AL w hw.le)
    (fun p hp=>(B p hp).2.1) (fun p hp=>(B p hp).2.2)
  have R : (fun x=>((actualWordSplits w).map (fun p=>p' p x)).sum)=actualLocalizedJet χ u (i::w) := by
    funext x
    simp only [actualLocalizedJet,actualWordSplits,List.map_append,List.sum_append,List.map_map]
    let S := actualWordSplits w
    change (S.map (fun p=>p' p x)).sum=
      (S.map (fun p=>cutoffAxisWord χ (i::p.1) x*u p.2 x)).sum+
      (S.map (fun p=>cutoffAxisWord χ p.1 x*u (i::p.2) x)).sum
    induction S with
    | nil => simp
    | cons p S H => simp only [List.map_cons,List.sum_cons,p',H]; ring
  rw [←R]
  exact e

#print axioms actualWordSplits_length
#print axioms actual_localized_jet_write
end
end EMClassification.Tod3.SpinWeak
