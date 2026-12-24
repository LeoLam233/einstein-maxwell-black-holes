import integration_tod3.SpinActualLocalWeakParallel
import integration_tod3.SpinActualDifferenceWeakL2
import Mathlib.MeasureTheory.Function.L2Space

/-! A true strong full-cube L² limit of spin components with
vanishing first-order connection errors solves the same local
weak parallel equation. The proof uses the actual compact tests
and original Lebesgue density, not a postulated limit equation. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

abbrev actualConnectionLocalL2 (O : Opens CubePoint) := Lp ℝ 2 (cubeLebesgue.restrict O)

theorem actual_local_connection_test_pairing
    {O : Opens CubePoint} {p : CubePoint→ℝ} (P : SmoothLocalTest O p)
    (u : actualConnectionLocalL2 O) :
    let H : MemLp p 2 (cubeLebesgue.restrict O) :=
      (P.1.continuous.memLp_of_hasCompactSupport P.2.1 (μ:=cubeLebesgue) (p:=2)).restrict O
    inner ℝ (H.toLp p) u=∫ x,p x*u x ∂cubeLebesgue := by
  intro H
  rw [MeasureTheory.L2.inner_def,←tested_integral_restrict_to_chart P u]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp H] with x h
  rw [Real.inner_apply,h,mul_comm]

theorem actual_local_connection_pairing_tends
    {O : Opens CubePoint} {p : CubePoint→ℝ} (P : SmoothLocalTest O p)
    (u : ℕ→actualConnectionLocalL2 O) (v : actualConnectionLocalL2 O)
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n=>∫ x,p x*u n x ∂cubeLebesgue) atTop (𝓝 (∫ x,p x*v x ∂cubeLebesgue)) := by
  let H : MemLp p 2 (cubeLebesgue.restrict O) :=
    (P.1.continuous.memLp_of_hasCompactSupport P.2.1 (μ:=cubeLebesgue) (p:=2)).restrict O
  have ct : Continuous (fun y : actualConnectionLocalL2 O=>inner ℝ (H.toLp p) y) :=
    continuous_const.inner continuous_id
  have E := ct.continuousAt.tendsto.comp h
  simpa only [Function.comp_def,actual_local_connection_test_pairing P] using E

theorem actual_local_connection_strong_limit_weak_parallel
    {J : Type*} [Fintype J] {O : Opens CubePoint} (k : Fin 3)
    (A : J→J→CubePoint→ℝ) (AS : ∀ i j,ContDiffOn ℝ ∞ (A i j) O)
    (u : ℕ→J→actualConnectionLocalL2 O) (v : J→actualConnectionLocalL2 O)
    (e : ℕ→J→actualConnectionLocalL2 O)
    (U : ∀ j,Tendsto (fun n=>u n j) atTop (𝓝 (v j)))
    (E : ∀ j,Tendsto (fun n=>e n j) atTop (𝓝 0))
    (tested : ∀ n i,TestedWeakDerivative cubeLebesgue O (cubeCoordinate k) (u n i)
      (fun y=>(∑ j,A i j y*u n j y)+e n i y)) :
    ∀ i,TestedWeakDerivative cubeLebesgue O (cubeCoordinate k) (v i)
      (fun y=>∑ j,A i j y*v j y) := by
  intro i p hp
  let t := fun j y=>p y*A i j y
  have ht (j : J) : SmoothLocalTest O (t j) := by
    have sub : tsupport (t j)⊆tsupport p := tsupport_mul_subset_left
    exact ⟨smooth_local_coefficient_cutoff hp (AS i j),
      hp.2.1.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans hp.2.2⟩
  let P := fun z : J→actualConnectionLocalL2 O=>∑ j,∫ x,t j x*z j x ∂cubeLebesgue
  let Q := fun z : actualConnectionLocalL2 O=>∫ x,p x*z x ∂cubeLebesgue
  let R := fun z : actualConnectionLocalL2 O=>∫ x,chartDirectional (cubeCoordinate k) p x*z x ∂cubeLebesgue
  have LI (z : actualConnectionLocalL2 O) : LocallyIntegrableOn z O cubeLebesgue :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp z).locallyIntegrable (by norm_num))
  have split (z : J→actualConnectionLocalL2 O) :
      (∫ x,p x*(∑ j,A i j x*z j x) ∂cubeLebesgue)=P z := by
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [integral_finsetSum _ (fun j _=>(ht j).integrable_mul (LI (z j)))]
  have sumI (z : J→actualConnectionLocalL2 O) :
      Integrable (fun x=>p x*(∑ j,A i j x*z j x)) cubeLebesgue := by
    simp_rw [Finset.mul_sum,←mul_assoc]
    exact integrable_finsetSum _ (fun j _=>(ht j).integrable_mul (LI (z j)))
  have point (n : ℕ) : P (u n)+Q (e n i)=-R (u n i) := by
    have hh := tested n i p hp
    simp_rw [mul_add] at hh
    rw [integral_add (sumI (u n)) (hp.integrable_mul (LI (e n i))),split] at hh
    exact hh
  have PL : Tendsto (fun n=>P (u n)) atTop (𝓝 (P v)) :=
    tendsto_finsetSum _ (fun j _=>actual_local_connection_pairing_tends (ht j) (fun n=>u n j) (v j) (U j))
  have q0 : Q 0=0 := by
    have ep := actual_local_connection_test_pairing hp (0 : actualConnectionLocalL2 O)
    dsimp only at ep
    rw [inner_zero_right] at ep
    exact ep.symm
  have ql := actual_local_connection_pairing_tends hp (fun n=>e n i) 0 (E i)
  change Tendsto (fun n=>Q (e n i)) atTop (𝓝 (Q 0)) at ql
  rw [q0] at ql
  have rl : Tendsto (fun n=>-R (u n i)) atTop (𝓝 (-R (v i))) :=
    (actual_local_connection_pairing_tends (hp.directional (cubeCoordinate k)) (fun n=>u n i) (v i) (U i)).neg
  have S : Tendsto (fun n=>P (u n)+Q (e n i)) atTop (𝓝 (P v)) := by
    simpa only [add_zero] using PL.add ql
  rw [split]
  exact tendsto_nhds_unique S (rl.congr (fun n=>(point n).symm))

theorem actual_local_strong_limits_with_small_connection_errors_are_smooth
    {J : Type*} [Fintype J] {O : Opens CubePoint} {x : CubePoint} (hx : x∈O)
    (A : Fin 3→J→J→CubePoint→ℝ) (AS : ∀ k i j,ContDiffOn ℝ ∞ (A k i j) O)
    (u : ℕ→J→actualConnectionLocalL2 O) (v : J→actualConnectionLocalL2 O)
    (e : ℕ→Fin 3→J→actualConnectionLocalL2 O)
    (U : ∀ j,Tendsto (fun n=>u n j) atTop (𝓝 (v j)))
    (E : ∀ k j,Tendsto (fun n=>e n k j) atTop (𝓝 0))
    (tested : ∀ n k i,TestedWeakDerivative cubeLebesgue O (cubeCoordinate k) (u n i)
      (fun y=>(∑ j,A k i j y*u n j y)+e n k i y)) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆O ∧
      ∃ q : J→CubePoint→ℝ,(∀ i,ContDiff ℝ ∞ (q i)) ∧
      (∀ i,q i=ᵐ[cubeLebesgue.restrict W] v i) ∧
      ∀ k i y,y∈W→chartDirectional (cubeCoordinate k) (q i) y=∑ j,A k i j y*q j y := by
  have P (k : Fin 3) := actual_local_connection_strong_limit_weak_parallel k (A k) (AS k) u v
      (fun n=>e n k) U (E k) (fun n=>tested n k)
  exact actual_local_weak_parallel_is_smooth O x hx (fun j y=>v j y) A
    (fun j=>locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp (v j)).locallyIntegrable (by norm_num))) AS P

#print axioms actual_local_connection_strong_limit_weak_parallel
#print axioms actual_local_strong_limits_with_small_connection_errors_are_smooth
end
end EMClassification.Tod3.SpinWeak
