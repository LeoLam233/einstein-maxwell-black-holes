import integration_tod3.SpinActualPeriodicSecondTest

/-! Differentiating the true scalar divergence principal coefficient
at the tested level. The leading commutator necessarily has one
derivative of A, so it will use only one weak derivative of u. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem smooth_real_finset_sum {ι : Type*} (S : Finset ι) (f : ι→CubePoint→ℝ)
    (h : ∀ j∈S,ContDiff ℝ ∞ (f j)) : ContDiff ℝ ∞ (fun x=>∑ j∈S,f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiff_const
  | @insert i S hi IH =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self i S)).add
      (IH (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem realAxisD_finset_sum {ι : Type*} (S : Finset ι) (f : ι→CubePoint→ℝ)
    (h : ∀ j∈S,ContDiff ℝ ∞ (f j)) (k : Fin 3) (x : CubePoint) :
    realAxisD k (fun y=>∑ j∈S,f j y) x=∑ j∈S,realAxisD k (f j) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold realAxisD chartDirectional
    rw [(hasFDerivAt_const (0:ℝ) x).fderiv]
    rfl
  | @insert i S hi IH =>
    have H : ∀ j∈S,ContDiff ℝ ∞ (f j) := fun j hj=>h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    change fderiv ℝ (f i+(fun y=>∑ j∈S,f j y)) x (cubeCoordinate k)=_
    rw [fderiv_add ((h i (Finset.mem_insert_self i S)).differentiable (by simp) x)
      ((smooth_real_finset_sum S f H).differentiable (by simp) x),add_apply]
    change realAxisD k (f i) x+realAxisD k (fun y=>∑ j∈S,f j y) x=_
    rw [IH H]

theorem realAxisD_divergence_commutator
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (k : Fin 3) (x : CubePoint) :
    realAxisD k (chartDivergenceScalar A p) x =
      chartDivergenceScalar A (realAxisD k p) x+
        chartDivergenceScalar (fun i j=>realAxisD k (A i j)) p x := by
  let q := fun i j y=>A i j y*realAxisD j p y
  have qC (i j : Fin 3) : ContDiff ℝ ∞ (q i j) := (hA i j).mul (smooth_chartDirectional hp _)
  change realAxisD k (fun y=>∑ i,∑ j,realAxisD i (q i j) y) x=_
  rw [realAxisD_finset_sum _ _ (fun i _=>smooth_real_finset_sum _ _ (fun j _=>
    smooth_chartDirectional (qC i j) _))]
  have inner (i : Fin 3) := realAxisD_finset_sum Finset.univ
    (fun j=>realAxisD i (q i j)) (fun j _=>smooth_chartDirectional (qC i j) _) k x
  simp_rw [inner]
  change (∑ i,∑ j,realAxisD k (realAxisD i (q i j)) x)=_
  have T (i j : Fin 3) :
      realAxisD k (realAxisD i (q i j)) x =
        realAxisD i (fun y=>A i j y*realAxisD j (realAxisD k p) y) x+
          realAxisD i (fun y=>realAxisD k (A i j) y*realAxisD j p y) x := by
    rw [realAxisD_mixed (q i j) (qC i j) k i x]
    have E : realAxisD k (q i j) =
        (fun y=>A i j y*realAxisD j (realAxisD k p) y)+
          (fun y=>realAxisD k (A i j) y*realAxisD j p y) := by
      funext y
      have J := writtenCubeDirectional_mul (A i j) (realAxisD j p)
        (hA i j) (smooth_chartDirectional hp _) k y
      change realAxisD k (q i j) y=
        realAxisD k (A i j) y*realAxisD j p y+A i j y*realAxisD k (realAxisD j p) y at J
      rw [J,realAxisD_mixed p hp k j y,Pi.add_apply,add_comm]
    rw [E]
    change fderiv ℝ ((fun y=>A i j y*realAxisD j (realAxisD k p) y)+
        (fun y=>realAxisD k (A i j) y*realAxisD j p y)) x (cubeCoordinate i)=_
    rw [fderiv_add (((hA i j).mul (smooth_chartDirectional (smooth_chartDirectional hp _) _)).differentiable (by simp) x)
      (((smooth_chartDirectional (hA i j) _).mul (smooth_chartDirectional hp _)).differentiable (by simp) x)]
    rfl
  simp_rw [T,Finset.sum_add_distrib]
  rfl

#print axioms realAxisD_finset_sum
#print axioms realAxisD_divergence_commutator
end
end EMClassification.Tod3.SpinWeak
