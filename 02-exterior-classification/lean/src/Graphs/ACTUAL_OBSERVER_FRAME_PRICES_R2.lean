import TOD4_GRAPH_ACTUAL_OBSERVER_COORDINATE_PRICE_R4
import TOD4_GRAPH_ACTUAL_OBSERVER_COVARIANT_FIRST

/-! Convert the true observer-positive frame price to the
same ambient tensors consumed in the weighted-angle estimate. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

theorem actualGraph_observer_bilinear_coordinate_bound
    (G : Cov2) (x u v : SpaceTimeModel) (C M N : ℝ) (hC : 0≤C) (hM : 0≤M)
    (hG : ∀ i j,|G x i j|≤C) (hU : ∀ i,|u i|≤M) (hV : ∀ i,|v i|≤N) :
    |chartB G x u v|≤16*C*M*N := by
  rw [chartB_eval]
  simp only [←mul_assoc]
  have H (i j : Ix4) : |G x i j*u i*v j|≤C*M*N := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hG i j) (hU i) (abs_nonneg _) hC)
      (hV j) (abs_nonneg _) (mul_nonneg hC hM)
  calc
    _ ≤ ∑ i : Ix4,|∑ j : Ix4,G x i j*u i*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Ix4,∑ j : Ix4,|G x i j*u i*v j| :=
      Finset.sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Ix4,∑ _j : Ix4,(C*M*N) :=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>H i j))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem actualGraph_observer_unit_coordinates_from_positive_price
    (g : R4) (V n e : V4) (v C₀ C₁ : ℝ) (hv : 1≤v)
    (hg : IsUnit g.det) (hs : g.transpose=g) (hV : frameTwoEval g V V= -1)
    (orthPos : ∀ w : V4,frameTwoEval g V w=0→0≤frameTwoEval g w w)
    (h₀ : ∀ i,|(g⁻¹) i i|≤C₀) (h₁ : ∀ i,|V i|≤C₁)
    (hn : frameTwoEval g n n= -1) (he : frameTwoEval g e e=1)
    (hnv : frameTwoEval g V n= -v) (hev : |frameTwoEval g V e|≤v) :
    ∀ i,|n i|≤Real.sqrt (3*(C₀+2*C₁^2))*v ∧ |e i|≤Real.sqrt (3*(C₀+2*C₁^2))*v := by
  intro i
  let M := C₀+2*C₁^2
  have hM : 0≤M := add_nonneg ((abs_nonneg _).trans (h₀ i)) (by positivity)
  have hv₀ : 0≤v := zero_le_one.trans hv
  have hS : 1≤v^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0≤v+1 by linarith)]
  have ne := actualGraph_observer_coordinate_price g V n i C₀ C₁ hg hs hV orthPos (h₀ i) (h₁ i)
  have ee := actualGraph_observer_coordinate_price g V e i C₀ C₁ hg hs hV orthPos (h₀ i) (h₁ i)
  rw [hn,hnv] at ne
  rw [he] at ee
  have hVE : (frameTwoEval g V e)^2≤v^2 := by
    rw [←sq_abs (frameTwoEval g V e)]
    exact pow_le_pow_left₀ (abs_nonneg _) hev _
  have hnP : -1+2*(-v)^2≤3*v^2 := by nlinarith only [hS]
  have heP : 1+2*(frameTwoEval g V e)^2≤3*v^2 := by linarith only [hS,hVE]
  have hc : 0≤3*M := by positivity
  have r (u : ℝ) (hu : u^2≤M*(3*v^2)) : |u|≤Real.sqrt (3*M)*v := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hv₀)
    rw [sq_abs,mul_pow,Real.sq_sqrt hc]
    exact hu.trans_eq (by ring)
  exact ⟨r (n i) (ne.trans (mul_le_mul_of_nonneg_left hnP hM)),
    r (e i) (ee.trans (mul_le_mul_of_nonneg_left heP hM))⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_observer_bilinear_coordinate_bound
#print axioms EMClassification.Tod4.actualGraph_observer_unit_coordinates_from_positive_price