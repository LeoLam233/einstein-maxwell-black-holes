import integration_tod3.StationaryPrimitivePoincare
import TOD4_LOCAL_POINCARE_R2

/-! The true coordinate two-form enters the degree-two Poincaré
lemma with precisely the three-index production exteriorDerivative.
This is what connects the local primitive w to the actual Θ slots. -/
namespace EMClassification.Tod3.StationaryPrimitive
open Set
open scoped BigOperators ContDiff
noncomputable section

def actualChartCurl (A : SpaceTimeModel→Ix4→ℝ) (x : SpaceTimeModel) (i j : Ix4) : ℝ :=
  chartPartial (fun z=>A z j) x i-chartPartial (fun z=>A z i) x j

theorem actual_chart_form_skew (G : Cov2) (x : SpaceTimeModel)
    (hs : ∀ i j,G x i j= -G x j i) (u v : SpaceTimeModel) :
    chartB G x u v= -chartB G x v u := by
  rw [chartB_eval,chartB_eval,← Finset.sum_neg_distrib,Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [hs i j]
  ring

theorem actual_chart_form_derivative_axes (G : Cov2) (x : SpaceTimeModel)
    (hd : DifferentiableAt ℝ (chartB G) x) (i j k : Ix4) :
    fderiv ℝ (chartB G) x (eAxis i) (eAxis j) (eAxis k) =
      chartPartial (fun y=>G y j k) x i := by
  have Q := (actual_form_pair_hasFDerivAt (chartB G) x (eAxis j) (eAxis k) hd).fderiv
  have E : (fun y=>chartB G y (eAxis j) (eAxis k))=(fun y=>G y j k) :=
    funext fun y=>chartB_axes G y j k
  rw [E] at Q
  exact (congrArg (fun L : SpaceTimeModel→L[ℝ] ℝ=>L (eAxis i)) Q).symm

def cyclicJet (C : SpaceTimeModel→L[ℝ] ChartBilinear)
    (a b c : SpaceTimeModel) : ℝ := C a b c+C b c a+C c a b

theorem actual_chart_closed_cyclic (G : Cov2) (x : SpaceTimeModel)
    (hd : DifferentiableAt ℝ (chartB G) x)
    (hc : ∀ i j k,exteriorDerivative G x i j k=0)
    (a b c : SpaceTimeModel) :
    cyclicJet (fderiv ℝ (chartB G) x) a b c=0 := by
  let C := fderiv ℝ (chartB G) x
  have ax (i j k : Ix4) : cyclicJet C (eAxis i) (eAxis j) (eAxis k)=0 := by
    unfold cyclicJet C
    rw [actual_chart_form_derivative_axes G x hd,actual_chart_form_derivative_axes G x hd,
      actual_chart_form_derivative_axes G x hd]
    exact hc i j k
  have eA (u v w : SpaceTimeModel) :
      cyclicJet C u v w=∑ i,u i*cyclicJet C (eAxis i) v w := calc
    _ = cyclicJet C (∑ i,u i • eAxis i) v w :=
      congrArg (fun z=>cyclicJet C z v w) (sum_smul_eAxis u).symm
    _ = _ := by
      simp only [cyclicJet,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,mul_add,
        Finset.sum_add_distrib]
  have eB (u v w : SpaceTimeModel) :
      cyclicJet C u v w=∑ i,v i*cyclicJet C u (eAxis i) w := calc
    _ = cyclicJet C u (∑ i,v i • eAxis i) w :=
      congrArg (fun z=>cyclicJet C u z w) (sum_smul_eAxis v).symm
    _ = _ := by
      simp only [cyclicJet,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,mul_add,
        Finset.sum_add_distrib]
  have eC (u v w : SpaceTimeModel) :
      cyclicJet C u v w=∑ i,w i*cyclicJet C u v (eAxis i) := calc
    _ = cyclicJet C u v (∑ i,w i • eAxis i) :=
      congrArg (fun z=>cyclicJet C u v z) (sum_smul_eAxis w).symm
    _ = _ := by
      simp only [cyclicJet,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,mul_add,
        Finset.sum_add_distrib]
  change cyclicJet C a b c=0
  rw [eA a b c]
  simp_rw [eB (eAxis _) b c,eC (eAxis _) (eAxis _) c,ax]
  simp only [mul_zero,Finset.sum_const_zero]

theorem actual_chart_two_form_primitive (G : Cov2) (U : Set SpaceTimeModel) (o : SpaceTimeModel)
    (hU : IsOpen U) (hC : Convex ℝ U) (ho : o∈U)
    (hB : ContDiffOn ℝ 1 (chartB G) U)
    (hs : ∀ x∈U,∀ i j,G x i j= -G x j i)
    (hd : ∀ x∈U,∀ i j k,exteriorDerivative G x i j k=0) :
    ∃ A : SpaceTimeModel→Ix4→ℝ,
      ∀ x∈U, (∀ i,DifferentiableAt ℝ (fun y=>A y i) x) ∧
        ∀ i j,actualChartCurl A x i j=G x i j := by
  let W := actualRadialOne (chartB G) o
  have Hp := actual_local_two_form_Poincare (chartB G) U o hU hC ho hB
    (fun x hx=>actual_chart_form_skew G x (hs x hx))
    (fun x hx a b c=>actual_chart_closed_cyclic G x
      (((hB x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero) (hd x hx) a b c)
  refine ⟨fun y i=>W y (eAxis i),fun x hx=>?_⟩
  obtain ⟨hWd,hCurl⟩ := Hp x hx
  refine ⟨fun i=>(ContinuousLinearMap.apply ℝ ℝ (eAxis i)).differentiableAt.comp x hWd,?_⟩
  intro i j
  unfold actualChartCurl chartPartial
  rw [Tod4.oneDerivative_axis W x (eAxis i) (eAxis j) hWd,
    Tod4.oneDerivative_axis W x (eAxis j) (eAxis i) hWd,
    hCurl (eAxis i) (eAxis j),chartB_axes]

#print axioms actual_chart_form_derivative_axes
#print axioms actual_chart_closed_cyclic
#print axioms actual_chart_two_form_primitive
end
end EMClassification.Tod3.StationaryPrimitive

