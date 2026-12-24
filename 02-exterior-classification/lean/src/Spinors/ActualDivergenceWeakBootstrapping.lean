import integration_tod3.SpinActualDivergenceWeakPrincipalDerivative

/-! First weak differentiation of the actual divergence equation.
The scalar source is moved onto the differentiated test without
differentiating it. The new divergence load uses only already
available weak gradients and one smooth coefficient derivative. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

theorem weak_chart_divergence_byParts_gradient
    {μ : Measure CubePoint} {Ω : Opens CubePoint}
    (B : Fin 3→Fin 3→CubePoint→ℝ) (hB : ∀ i j,ContDiff ℝ ∞ (B i j))
    (u : CubePoint→ℝ) (G : Fin 3→CubePoint→ℝ)
    (uI : LocallyIntegrableOn u Ω μ) (GI : ∀ i,LocallyIntegrableOn (G i) Ω μ)
    (d : ∀ i,TestedWeakDerivative μ Ω (cubeCoordinate i) u (G i))
    (p : CubePoint→ℝ) (hp : SmoothLocalTest Ω p) :
    (∫ x,chartDivergenceScalar B p x*u x ∂μ)=
      -(∫ x,∑ i,∑ j,B i j x*realAxisD j p x*G i x ∂μ) := by
  let t := fun i j x=>B i j x*realAxisD j p x
  have h (i j : Fin 3) : SmoothLocalTest Ω (t i j) :=
    (hp.directional (cubeCoordinate j)).mul_left (hB i j)
  let P := fun i j x=>realAxisD i (t i j) x*u x
  let Q := fun i j x=>t i j x*G i x
  have PI (i j : Fin 3) : Integrable (P i j) μ := ((h i j).directional _).integrable_mul uI
  have QI (i j : Fin 3) : Integrable (Q i j) μ := (h i j).integrable_mul (GI i)
  have E (i j : Fin 3) : (∫ x,P i j x ∂μ)=-(∫ x,Q i j x ∂μ) := by
    have J := d i (t i j) (h i j)
    change (∫ x,Q i j x ∂μ)=-(∫ x,P i j x ∂μ) at J
    linarith only [J]
  have H : (fun x=>chartDivergenceScalar B p x*u x)=(fun x=>∑ i,∑ j,P i j x) := by
    funext x
    simp only [chartDivergenceScalar,Finset.sum_mul,P,t]
  rw [H]
  have S (R : Fin 3→Fin 3→CubePoint→ℝ) (rI : ∀ i j,Integrable (R i j) μ) :
      (∫ x,∑ i,∑ j,R i j x ∂μ)=∑ i,∑ j,(∫ x,R i j x ∂μ) := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _=>integral_finsetSum _ (fun j _=>rI i j))
    · exact fun i _=>integrable_finsetSum _ (fun j _=>rI i j)
  change (∫ x,∑ i,∑ j,P i j x ∂μ)=-(∫ x,∑ i,∑ j,Q i j x ∂μ)
  rw [S P PI,S Q QI]
  simp_rw [E,Finset.sum_neg_distrib]

def differentiatedWeakDivergenceFlux (A : Fin 3→Fin 3→CubePoint→ℝ) (f : CubePoint→ℝ)
    (G K : Fin 3→CubePoint→ℝ) (k j : Fin 3) (x : CubePoint) : ℝ :=
  (if j=k then -f x else 0)+K j x+∑ i,realAxisD k (A i j) x*G i x

theorem differentiatedWeakDivergenceFlux_test
    (A : Fin 3→Fin 3→CubePoint→ℝ) (f : CubePoint→ℝ)
    (G K : Fin 3→CubePoint→ℝ) (k : Fin 3) (p : CubePoint→ℝ) (x : CubePoint) :
    firstOrderTestLoad 0 (differentiatedWeakDivergenceFlux A f G K k) p x =
      -(realAxisD k p x*f x)+(∑ j,realAxisD j p x*K j x)+
        ∑ i,∑ j,realAxisD k (A i j) x*realAxisD j p x*G i x := by
  classical
  unfold firstOrderTestLoad differentiatedWeakDivergenceFlux
  simp only [Pi.zero_apply,mul_zero,zero_add,mul_add,Finset.sum_add_distrib,mul_ite]
  change (∑ j,if j=k then realAxisD j p x*(-f x) else 0)+
    (∑ j,realAxisD j p x*K j x)+
      (∑ j,realAxisD j p x*∑ i,realAxisD k (A i j) x*G i x)=_
  have D : (∑ j : Fin 3,if j=k then realAxisD j p x*(-f x) else 0)=realAxisD k p x*(-f x) := by simp
  rw [D,mul_neg]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 2100000 in
theorem actual_differentiate_weak_chart_divergence
    {μ : Measure CubePoint} {Ω : Opens CubePoint}
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (u f : CubePoint→ℝ) (F G K : Fin 3→CubePoint→ℝ) (k : Fin 3)
    (uI : LocallyIntegrableOn u Ω μ) (fI : LocallyIntegrableOn f Ω μ)
    (FI : ∀ i,LocallyIntegrableOn (F i) Ω μ)
    (GI : ∀ i,LocallyIntegrableOn (G i) Ω μ) (KI : ∀ i,LocallyIntegrableOn (K i) Ω μ)
    (du : ∀ i,TestedWeakDerivative μ Ω (cubeCoordinate i) u (G i))
    (dF : ∀ j,TestedWeakDerivative μ Ω (cubeCoordinate k) (F j) (K j))
    (eq : weakChartDivergenceEquation μ Ω A u f F) :
    weakChartDivergenceEquation μ Ω A (G k) 0 (differentiatedWeakDivergenceFlux A f G K k) := by
  intro p hp
  let B := fun i j=>realAxisD k (A i j)
  have hB (i j : Fin 3) : ContDiff ℝ ∞ (B i j) := smooth_chartDirectional (hA i j) _
  let P := realAxisD k p
  have hp' : SmoothLocalTest Ω P := hp.directional _
  have d₁ := du k (chartDivergenceScalar A p) (chart_divergence_test A hA hp)
  have Pa : Integrable (fun x=>chartDivergenceScalar A P x*u x) μ :=
    (chart_divergence_test A hA hp').integrable_mul uI
  have Pb : Integrable (fun x=>chartDivergenceScalar B p x*u x) μ :=
    (chart_divergence_test B hB hp).integrable_mul uI
  have T : (∫ x,realAxisD k (chartDivergenceScalar A p) x*u x ∂μ)=
      (∫ x,chartDivergenceScalar A P x*u x ∂μ)+(∫ x,chartDivergenceScalar B p x*u x ∂μ) := by
    refine (integral_congr_ae (ae_of_all μ (fun x=>?_))).trans (integral_add Pa Pb)
    change realAxisD k (chartDivergenceScalar A p) x*u x=
      chartDivergenceScalar A P x*u x+chartDivergenceScalar B p x*u x
    rw [realAxisD_divergence_commutator A hA p hp.1 k x,add_mul]
  have Aeq := eq P hp'
  have Beq := weak_chart_divergence_byParts_gradient B hB u G uI GI du p hp
  let s := fun x=>realAxisD k p x*f x
  let t := fun j x=>realAxisD j P x*F j x
  let r := fun j x=>realAxisD j p x*K j x
  let w := fun i j x=>B i j x*realAxisD j p x*G i x
  have sI : Integrable s μ := hp'.integrable_mul fI
  have tI (j : Fin 3) : Integrable (t j) μ := (hp'.directional _).integrable_mul (FI j)
  have rI (j : Fin 3) : Integrable (r j) μ := (hp.directional _).integrable_mul (KI j)
  have wI (i j : Fin 3) : Integrable (w i j) μ :=
    ((hp.directional (cubeCoordinate j)).mul_left (hB i j)).integrable_mul (GI i)
  have Q (j : Fin 3) : (∫ x,t j x ∂μ)=-(∫ x,r j x ∂μ) := by
    have H := dF j (realAxisD j p) (hp.directional _)
    have o : (fun x=>realAxisD k (realAxisD j p) x*F j x)=(t j) := by
      funext x
      exact congrArg (·*F j x) (realAxisD_mixed p hp.1 k j x)
    change (∫ x,r j x ∂μ)=-(∫ x,realAxisD k (realAxisD j p) x*F j x ∂μ) at H
    rw [o] at H
    linarith only [H]
  have ints (q : Fin 3→CubePoint→ℝ) (qI : ∀ j,Integrable (q j) μ) :
      (∫ x,∑ j,q j x ∂μ)=∑ j,(∫ x,q j x ∂μ) :=
    integral_finsetSum _ (fun j _=>qI j)
  have Tr : (∫ x,∑ j,t j x ∂μ)=-(∫ x,∑ j,r j x ∂μ) := by
    rw [ints t tI,ints r rI]
    simp_rw [Q,Finset.sum_neg_distrib]
  have Areal : (∫ x,firstOrderTestLoad f F P x ∂μ)=
      (∫ x,s x ∂μ)-(∫ x,∑ j,r j x ∂μ) := by
    change (∫ x,s x+∑ j,t j x ∂μ)=_
    rw [integral_add sI (integrable_finsetSum _ (fun j _=>tI j)),Tr]
    exact (sub_eq_add_neg _ _).symm
  have Vr : (∫ x,firstOrderTestLoad 0 (differentiatedWeakDivergenceFlux A f G K k) p x ∂μ)=
      -(∫ x,s x ∂μ)+(∫ x,∑ j,r j x ∂μ)+(∫ x,∑ i,∑ j,w i j x ∂μ) := by
    simp_rw [differentiatedWeakDivergenceFlux_test]
    change (∫ x,(-s x+∑ j,r j x)+∑ i,∑ j,w i j x ∂μ)=_
    have rJ := integrable_finsetSum Finset.univ (fun j _=>rI j)
    have wJ := integrable_finsetSum Finset.univ (fun i _=>integrable_finsetSum Finset.univ (fun j _=>wI i j))
    let R := fun x=>∑ j,r j x
    let W := fun x=>∑ i,∑ j,w i j x
    change (∫ x,((-s+R) x)+W x ∂μ)=_
    calc
      _ = (∫ x,(-s+R) x ∂μ)+(∫ x,W x ∂μ) := integral_add (sI.neg.add rJ) wJ
      _ = _ := by
        have E := integral_add sI.neg rJ
        change (∫ x,(-s+R) x ∂μ)=(∫ x,-s x ∂μ)+(∫ x,R x ∂μ) at E
        rw [E,integral_neg]
  change (∫ x,chartDivergenceScalar A p x*G k x ∂μ)=
    -(∫ x,realAxisD k (chartDivergenceScalar A p) x*u x ∂μ) at d₁
  rw [d₁,T,Aeq,Areal,Beq,Vr]
  change -((∫ x,s x ∂μ)-(∫ x,∑ j,r j x ∂μ)+ -(∫ x,∑ i,∑ j,w i j x ∂μ))=_
  ring

#print axioms weak_chart_divergence_byParts_gradient
#print axioms actual_differentiate_weak_chart_divergence
end
end EMClassification.Tod3.SpinWeak
