import C30RLead14AngleGeometryR3
import TOD4_GRAPH_ACTUAL_ANGLE_CONTRACTED_CODAZZI_R2
import TOD4_GRAPH_ACTUAL_OBSERVER_FRAME_PRICES_R2
import TOD4_GRAPH_ACTUAL_OBSERVER_AMBIENT_SECOND_PRICE_R3
import TOD4_GRAPH_ACTUAL_OBSERVER_AMBIENT_RICCI_R6

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

/-- One finite coordinate comparison for any written bilinear form. -/
theorem c30rLead14_scalar_bilinear_axis_price
    (L : SpaceTimeModel→L[ℝ](SpaceTimeModel→L[ℝ]ℝ))
    (x y : SpaceTimeModel) (A U W : ℝ) (A0 : 0≤A) (U0 : 0≤U)
    (X : actualGraphWrittenCoordinateBound U x)
    (Y : actualGraphWrittenCoordinateBound W y)
    (P : ∀ a b,|L (eAxis a) (eAxis b)|≤A) :
    |L x y|≤16*A*U*W := by
  have H : L x y=∑ a : Ix4,∑ b : Ix4,L (eAxis a) (eAxis b)*x a*y b := by
    calc
      _ = L (∑ a : Ix4,x a • eAxis a) (∑ b : Ix4,y b • eAxis b) := by
        rw [sum_smul_eAxis,sum_smul_eAxis]
      _ = _ := by
        simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))
  rw [H]
  calc
    _ ≤ ∑ a : Ix4,|∑ b : Ix4,L (eAxis a) (eAxis b)*x a*y b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Ix4,∑ b : Ix4,|L (eAxis a) (eAxis b)*x a*y b| :=
      Finset.sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ : Ix4,∑ _ : Ix4,A*U*W := by
      refine Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>?_))
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (P a b) (X a) (abs_nonneg _) A0)
        (Y b) (abs_nonneg _) (mul_nonneg A0 U0)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- Contracted Codazzi gets a price from the actual raw Ricci jets; no
independent estimate on a derivative of the second fundamental form. -/
theorem c30rLead14_angle_codazzi_price_from_original_ricci
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (z : Ix3→SpaceModel) (k : Ix3→Ix3→SpaceModel→ℝ) (V : SpaceTimeModel)
    (e : Ix4→SpaceTimeModel) (he₀ : e 0=n x)
    (he : ∀ l : Ix3,e l.succ=fderiv ℝ j x (z l))
    (A L v : ℝ) (A0 : 0≤A) (L0 : 0≤L) (v0 : 0≤v)
    (H : ∀ a b,|ricci G (j x) a b|≤A)
    (hn : actualGraphWrittenCoordinateBound (L*v) (n x))
    (ht : ∀ l : Ix3,actualGraphWrittenCoordinateBound (L*v) (fderiv ℝ j x (z l)))
    (hV : ∀ l : Ix3,|chartB G (j x) (fderiv ℝ j x (z l)) V|≤v)
    (hc : ∀ l : Ix3,(∑ i : Ix3,fderiv ℝ (k i l) x (z i))=
      normActualHamiltonianRicci G (j x) e 0 l.succ) :
    |∑ i : Ix3,∑ l : Ix3,(fderiv ℝ (k i l) x (z i))*
      chartB G (j x) (fderiv ℝ j x (z l)) V|≤48*A*L^2*v^3 := by
  let R : Cov2 := fun _=>Matrix.of (ricci G (j x))
  let g := chartB G (j x)
  let E (l : Ix3) := fderiv ℝ j x (z l)
  let w (l : Ix3) := g (E l) V
  change |∑ i : Ix3,∑ l : Ix3,(fderiv ℝ (k i l) x (z i))*w l|≤_
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,hc]
  have eq (l : Ix3) :
      normActualHamiltonianRicci G (j x) e 0 l.succ=chartB R (j x) (n x) (E l) := by
    unfold normActualHamiltonianRicci
    rw [←show R (j x)=Matrix.of (ricci G (j x)) from rfl,
      norm_frame_pull_reads_actual_cov R (j x) e,he₀,he l]
  simp_rw [eq]
  calc
    _ ≤ ∑ l : Ix3,|chartB R (j x) (n x) (E l)*w l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Ix3,16*A*(L*v)*(L*v)*v := by
      refine Finset.sum_le_sum (fun l _=>?_); rw [abs_mul]
      exact mul_le_mul
        (actualGraph_observer_bilinear_coordinate_bound R (j x) (n x) (E l) A (L*v) (L*v)
          A0 (mul_nonneg L0 v0) H hn (ht l)) (hV l) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- A fixed bound for each actual column of the normal derivative from
the real shape entries, and the same bound for its pairing with the
actual first derivative of the observer. -/
theorem c30rLead14_angle_first_prices_from_written_jets
    (G : Cov2) (j n V : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (z : Ix3→SpaceModel) (k : Ix3→Ix3→SpaceModel→ℝ)
    (A L B v : ℝ) (A0 : 0≤A) (L0 : 0≤L) (B0 : 0≤B) (v0 : 0≤v)
    (hG : ∀ a b,|G (j x) a b|≤A)
    (hn : actualGraphWrittenCoordinateBound (L*v) (n x))
    (ht : ∀ l : Ix3,actualGraphWrittenCoordinateBound (L*v) (fderiv ℝ j x (z l)))
    (dV : ∀ l : Ix3,actualGraphWrittenCoordinateBound (B*v)
      (normCutPullNabla G j V x (z l)))
    (dk : ∀ i,normCutPullNabla G j n x (z i)=
      ∑ l : Ix3,k i l x • fderiv ℝ j x (z l)) :
    let Q := ∑ a : Ix3,∑ b : Ix3,(k a b x)^2
    (∀ i : Ix3,|chartB G (j x) (normCutPullNabla G j n x (z i))
      (normCutPullNabla G j V x (z i))|≤48*A*L*B*Real.sqrt Q*v^2) ∧
    (∀ i : Ix3,|chartB G (j x) (n x) (normCutPullNabla G j V x (z i))|≤16*A*L*B*v^2) := by
  let Q := ∑ a : Ix3,∑ b : Ix3,(k a b x)^2
  have Q0 : 0≤Q := Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have K (i l : Ix3) : |k i l x|≤Real.sqrt Q := by
    have S₁ : (k i l x)^2≤∑ b : Ix3,(k i b x)^2 :=
      Finset.single_le_sum (f:=fun b : Ix3=>(k i b x)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ l)
    have S₂ : (∑ b : Ix3,(k i b x)^2)≤Q :=
      Finset.single_le_sum (f:=fun a : Ix3=>∑ b : Ix3,(k a b x)^2)
        (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt Q0]
    exact S₁.trans S₂
  have C (i : Ix3) :
      actualGraphWrittenCoordinateBound (3*Real.sqrt Q*(L*v)) (normCutPullNabla G j n x (z i)) := by
    intro a
    have e := congrArg (axisRead a) (dk i)
    simp only [map_sum,map_smul,smul_eq_mul] at e
    change (normCutPullNabla G j n x (z i)) a=
      ∑ l : Ix3,k i l x*(fderiv ℝ j x (z l)) a at e
    rw [e]
    calc
      _ ≤ ∑ l : Ix3,|k i l x*(fderiv ℝ j x (z l)) a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Ix3,Real.sqrt Q*(L*v) := by
        refine Finset.sum_le_sum (fun l _=>?_); rw [abs_mul]
        exact mul_le_mul (K i l) (ht l a) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  constructor
  · intro i
    exact (actualGraph_observer_bilinear_coordinate_bound G (j x) _ _ A
      (3*Real.sqrt Q*(L*v)) (B*v) A0 (by positivity) hG (C i) (dV i)).trans_eq (by ring)
  · intro i
    exact (actualGraph_observer_bilinear_coordinate_bound G (j x) _ _ A
      (L*v) (B*v) A0 (by positivity) hG hn (dV i)).trans_eq (by ring)

set_option maxHeartbeats 0 in
/-- Read the second observer price from the same ambient derivative
and actual maximal trace, without a uniform bound on the shape tensor. -/
theorem c30rLead14_angle_second_price_from_ambient_maximal_trace
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) (A L B v : ℝ)
    (A0 : 0≤A) (L0 : 0≤L) (B0 : 0≤B) (v0 : 0≤v)
    (M : MetricConnectionAt G (j x)) (J : ContDiffAt ℝ (1+1) j x)
    (VS : ContDiffAt ℝ (1+1) V (j x))
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y∧DifferentiableAt ℝ V (j y))
    (hG : ∀ a b,|G (j x) a b|≤A)
    (hN : actualGraphWrittenCoordinateBound (L*v) (n x))
    (hV : ∀ i : Ix3,actualGraphWrittenCoordinateBound (B*v^2)
      (actualGraphAmbientObserverSecond G V (j x) (fderiv ℝ j x (z i)) (fderiv ℝ j x (z i))))
    (max : (∑ i : Ix3,immersionSecond G j x (z i) (z i))=0) :
    |∑ i : Ix3,chartB G (j x) (n x)
      (normCutPullNabla G j (fun y=>normCutPullNabla G j (V∘j) y (z i)) x (z i))|≤48*A*L*B*v^3 := by
  rw [←map_sum,actualGraph_observer_pull_second_trace_maximal G j V x z M J VS near max,map_sum]
  calc
    _ ≤ ∑ i : Ix3,|chartB G (j x) (n x)
        (actualGraphAmbientObserverSecond G V (j x) (fderiv ℝ j x (z i)) (fderiv ℝ j x (z i)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Ix3,16*A*(L*v)*(B*v^2) := by
      refine Finset.sum_le_sum (fun i _=>?_); exact
        actualGraph_observer_bilinear_coordinate_bound G (j x) _ _ A (L*v) (B*v^2)
          A0 (by positivity) hG hN (hV i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- The ambient Hessian of the same clock is a bilinear coefficient of
the actual ambient connection, avoiding derivatives of the graph. -/
def c30rLead14ClockHessianCLM (G : Cov2) (σ : SpaceTimeModel→ℝ) (p : SpaceTimeModel) :
    SpaceTimeModel→L[ℝ](SpaceTimeModel→L[ℝ]ℝ) :=
  fderiv ℝ (fderiv ℝ σ) p -
    (((ContinuousLinearMap.compL ℝ SpaceTimeModel SpaceTimeModel ℝ) (fderiv ℝ σ p)).comp
      (chartGamma G p))

theorem c30rLead14ClockHessianCLM_apply (G : Cov2) (σ : SpaceTimeModel→ℝ) (p a b : SpaceTimeModel) :
    c30rLead14ClockHessianCLM G σ p a b=c30rLead14ActualClockHessian G σ p a b := rfl

set_option maxHeartbeats 0 in
theorem c30rLead14_true_maximal_clock_lapse_price
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (j : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel)
    (J : ContDiffAt ℝ 2 j x) (S : ContDiffAt ℝ 2 σ (j x))
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ σ (j y))
    (n : SpaceTimeModel) (k : Ix3→ℝ)
    (split : ∀ i,immersionSecond G j x (z i) (z i)=k i • n) (max : ∑ i : Ix3,k i=0)
    (A L v : ℝ) (A0 : 0≤A) (L0 : 0≤L) (v0 : 0≤v)
    (H : ∀ a b,|c30rLead14ActualClockHessian G σ (j x) (eAxis a) (eAxis b)|≤A)
    (P : ∀ i : Ix3,actualGraphWrittenCoordinateBound (L*v) (fderiv ℝ j x (z i))) :
    -(48*A*L^2*v^2)≤∑ i : Ix3,fderiv ℝ (fderiv ℝ (σ∘j)) x (z i) (z i) := by
  rw [c30rLead14_true_maximal_clock_has_no_extra_shape_term G σ j x z J S near n k split max]
  have T (i : Ix3) : -(16*A*(L*v)*(L*v)) ≤
      c30rLead14ActualClockHessian G σ (j x) (fderiv ℝ j x (z i)) (fderiv ℝ j x (z i)) := by
    have b := c30rLead14_scalar_bilinear_axis_price (c30rLead14ClockHessianCLM G σ (j x))
      (fderiv ℝ j x (z i)) (fderiv ℝ j x (z i)) A (L*v) (L*v)
      A0 (by positivity) (P i) (P i) H
    rw [c30rLead14ClockHessianCLM_apply] at b
    simpa only [neg_neg] using (((neg_le_abs _).trans b) |> neg_le_neg)
  have t := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Ix3))=>T i)
  calc
    _ = ∑ _ : Ix3,-(16*A*(L*v)*(L*v)) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    _ ≤ _ := t

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_scalar_bilinear_axis_price
#print axioms EMClassification.Tod4.c30rLead14_angle_codazzi_price_from_original_ricci
#print axioms EMClassification.Tod4.c30rLead14_angle_first_prices_from_written_jets
#print axioms EMClassification.Tod4.c30rLead14_angle_second_price_from_ambient_maximal_trace
#print axioms EMClassification.Tod4.c30rLead14_true_maximal_clock_lapse_price
