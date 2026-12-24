import TOD4_ACTUAL_WEDGE_RICCI_R8
import TOD4_ORIGINAL_KOMAR_DUAL_STATIONARITY_R4
import TOD4_ORIGINAL_PRIMITIVE_CHART_READ_R2

/-! The actual local twist identity of C30R L459–65. It precedes
choosing the global additive constants, and uses the same metric,
stationary generator, oriented two-form and its dual throughout. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped BigOperators Manifold Topology Matrix
noncomputable section

theorem pointDoubleInsertion_zero (T : Ix4 → ℝ) (B : Matrix Ix4 Ix4 ℝ)
    (hB : ∀ i j, B i j = -B j i) :
    (∑ i : Ix4, T i * realPointContraction T B i) = 0 := by
  unfold realPointContraction
  simp only [Finset.mul_sum]
  have h : (∑ i : Ix4, ∑ j : Ix4,T i*(T j*B j i)) =
      -(∑ i : Ix4, ∑ j : Ix4,T i*(T j*B j i)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hB i j]
    ring
  linarith only [h]

theorem pointWedge_contraction_actual (T : Ix4 → ℝ) (F G : Matrix Ix4 Ix4 ℝ)
    (hF : ∀ i j,F i j = -F j i) (hG : ∀ i j,G i j = -G j i) (i j : Ix4) :
    (∑ k : Ix4,T k*(complexOriginalWedge T F G k i j).im) =
      -2*(realPointContraction T F i * realPointContraction T G j -
        realPointContraction T F j * realPointContraction T G i) := by
  let A := realPointContraction T F
  let B := realPointContraction T G
  have hReverse (G : Matrix Ix4 Ix4 ℝ) (hG : ∀ i j,G i j = -G j i) (j : Ix4) :
      (∑ k : Ix4,T k*G j k) = -realPointContraction T G j := by
    unfold realPointContraction
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hG j k]
    ring
  have hWedge (D : Ix4 → ℝ) (H : Matrix Ix4 Ix4 ℝ)
      (hH : ∀ i j,H i j = -H j i) :
      (∑ k : Ix4,T k*realPointWedge D H k i j) =
        (∑ k : Ix4,T k*D k)*H i j - D i*realPointContraction T H j +
          D j*realPointContraction T H i := by
    simp only [realPointWedge,mul_add,Finset.sum_add_distrib]
    have h₀ : (∑ k : Ix4,T k*(D k*H i j)) = (∑ k : Ix4,T k*D k)*H i j := by
      simp only [Finset.sum_mul,mul_assoc]
    have h₁ : (∑ k : Ix4,T k*(D i*H j k)) = D i*(∑ k : Ix4,T k*H j k) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    have h₂ : (∑ k : Ix4,T k*(D j*H k i)) = D j*(realPointContraction T H i) := by
      unfold realPointContraction
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [h₀,h₁,h₂,hReverse H hH]
    ring
  have hParts (k : Ix4) := (actualMaxwellWedge_parts T F G k i j).2
  simp only [hParts,mul_sub,Finset.sum_sub_distrib]
  rw [hWedge A G hG,hWedge B F hF,pointDoubleInsertion_zero T F hF,
    pointDoubleInsertion_zero T G hG]
  unfold A B
  ring

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalTwist_d_same_Maxwell
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hOut : (extChartAt STModel p).symm x ∈ H.outside) (i j : Ix4) :
    let V := fun y a => writtenGenerator H.flow p y a
    let K := actualExteriorOne (fun y => H.g y (H.T y))
    let F := coordTensor H.F p
    let G := coordTensor (actualOrientedDual o H.g H.F) p
    let L := coordTensor (actualOrientedDual o H.g K) p
    dOne (contractTwo V L) x i j =
      4*(contractTwo V F x i * contractTwo V G x j -
        contractTwo V F x j * contractTwo V G x i) := by
  let V := fun y a => writtenGenerator H.flow p y a
  let K := actualExteriorOne (fun y => H.g y (H.T y))
  let F := coordTensor H.F p
  let G := coordTensor (actualOrientedDual o H.g H.F) p
  let L := coordTensor (actualOrientedDual o H.g K) p
  let W := writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p)
  have hW : MetricJetAt W x := actualOriginalKillingTwo_metricJet H p x hx
  have hK : MetricJetAt (coordTensor K p) x := by
    intro u v
    have hk : (fun y => coordTensor K p y u v) =ᶠ[𝓝 x] fun y => W y u v := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
      exact actualKillingTwo_is_exteriorOne H p y hy u v
    exact (hW u v).congr_of_eventuallyEq hk
  have hL : MetricJetAt L x :=
    actualOrientedDual_of_actualJet H.actualOutside_isOpen o H.g K H.g_smooth H.lorentz p x hx hOut hK
  have dV (a : Ix4) : DifferentiableAt ℝ (fun y => V y a) x :=
    (axisRead a).differentiableAt.comp x ((H.norm_original_true_written_killing p hx).1.differentiableAt (by decide))
  have hLAlt : ∀ y a b, L y a b = -L y b a :=
    coordTensor_skew _ (actualOrientedDual_isAlternating o H.g K) p
  have hX (k : Ix4) : exteriorDerivative L x k i j =
      2*(complexOriginalWedge (V x) (F x) (G x) k i j).im := by
    rw [actualOriginalKomar_signed_chart H o p x hx hOut k i j,
      actualOriginalMaxwellWedge_reads_Ricci H o p x hx hOut k i j]
    ring
  have hComp : (∑ k : Ix4, V x k*exteriorDerivative L x k i j) =
      2*(∑ k : Ix4,V x k*(complexOriginalWedge (V x) (F x) (G x) k i j).im) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hX k]
    ring
  change dOne (contractTwo V L) x i j = _
  rw [cartanTwo V L x i j dV hL hLAlt, actualOriginalKomarDual_lie_zero H o p x hx hOut i j,hComp,zero_sub]
  rw [pointWedge_contraction_actual (V x) (F x) (G x)
    (coordTensor_skew H.F H.F_alt p x)
    (coordTensor_skew _ (actualOrientedDual_isAlternating o H.g H.F) p x) i j]
  change -(2 * (-2*(contractTwo V F x i*contractTwo V G x j -
    contractTwo V F x j*contractTwo V G x i))) = _
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.pointWedge_contraction_actual
#print axioms EMClassification.Tod4.actualOriginalTwist_d_same_Maxwell