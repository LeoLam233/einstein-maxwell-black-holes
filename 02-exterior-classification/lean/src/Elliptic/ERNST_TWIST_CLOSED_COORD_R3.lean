import TOD4_ACTUAL_TWIST_MAXWELL_R3
import TOD4_ERNST_REAL_IMAGINARY_R3

/-! A closed corrected real twist covector is obtained by
subtracting exactly 2(a db-b da), using the two original same-field
contractions rather than assuming a C² upgrade for the primitives. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped BigOperators Manifold Topology
noncomputable section

theorem contractTwo_scalar_differentiable (V : CoordVector) (F : Cov2)
    (x : SpaceTimeModel) (i : Ix4)
    (hV : ∀ a, DifferentiableAt ℝ (fun y => V y a) x) (hF : MetricJetAt F x) :
    DifferentiableAt ℝ (fun y => contractTwo V F y i) x := by
  unfold contractTwo
  apply DifferentiableAt.fun_sum
  intro j _
  exact (hV j).mul (hF j i)

theorem scalarTwistCorrection_closed
    (w P Q : CoordOne) (a b : SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (i j : Ix4)
    (dw : ∀ k, DifferentiableAt ℝ (fun y => w y k) x)
    (dP : ∀ k, DifferentiableAt ℝ (fun y => P y k) x)
    (dQ : ∀ k, DifferentiableAt ℝ (fun y => Q y k) x)
    (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x)
    (ha : ∀ k, chartPartial a x k = P x k) (hb : ∀ k, chartPartial b x k = Q x k)
    (hP : dOne P x i j = 0) (hQ : dOne Q x i j = 0)
    (hW : dOne w x i j = 4*(P x i*Q x j-P x j*Q x i)) :
    dOne (fun y k => w y k - 2*(a y*Q y k-b y*P y k)) x i j = 0 := by
  have hD (l k : Ix4) :
      chartPartial (fun y => w y k-2*(a y*Q y k-b y*P y k)) x l =
        chartPartial (fun y => w y k) x l-
          2*(P x l*Q x k+a x*chartPartial (fun y => Q y k) x l-
            (Q x l*P x k+b x*chartPartial (fun y => P y k) x l)) := by
    have hc := ((da.mul (dQ k)).sub (db.mul (dP k)))
    rw [chartPartial_difference (fun y => w y k) (fun y => 2*(a y*Q y k-b y*P y k))
        x l (dw k) ((differentiableAt_const (2:ℝ)).mul hc),
      chartPartial_product (fun _ => (2:ℝ)) (fun y => a y*Q y k-b y*P y k)
        x l (differentiableAt_const (2:ℝ)) hc,
      chartPartial_difference (fun y => a y*Q y k) (fun y => b y*P y k)
        x l (da.mul (dQ k)) (db.mul (dP k)),
      chartPartial_product a (fun y => Q y k) x l da (dQ k),
      chartPartial_product b (fun y => P y k) x l db (dP k),ha,hb]
    have hz : chartPartial (fun _ : SpaceTimeModel => (2:ℝ)) x l = 0 := by simp [chartPartial]
    rw [hz]
    ring
  unfold dOne at hP hQ hW ⊢
  rw [hD i j,hD j i]
  linear_combination hW-2*a x*hQ+2*b x*hP

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalErnst_twist_closed_chart
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b : M → ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (hd : (extChartAt STModel p).symm x ∈ H.outside)
    (ha : HasMFDerivAt STModel RModel a ((extChartAt STModel p).symm x)
      (H.F ((extChartAt STModel p).symm x) (H.T ((extChartAt STModel p).symm x))))
    (hb : HasMFDerivAt STModel RModel b ((extChartAt STModel p).symm x)
      (actualOrientedDual o H.g H.F ((extChartAt STModel p).symm x) (H.T ((extChartAt STModel p).symm x))))
    (i j : Ix4) :
    let V := fun y a => writtenGenerator H.flow p y a
    let K := actualExteriorOne (fun y => H.g y (H.T y))
    let F := coordTensor H.F p
    let G := coordTensor (actualOrientedDual o H.g H.F) p
    let L := coordTensor (actualOrientedDual o H.g K) p
    let A := a ∘ (extChartAt STModel p).symm
    let B := b ∘ (extChartAt STModel p).symm
    dOne (fun y k => contractTwo V L y k -
      2*(A y*contractTwo V G y k-B y*contractTwo V F y k)) x i j = 0 := by
  let V := fun y a => writtenGenerator H.flow p y a
  let K := actualExteriorOne (fun y => H.g y (H.T y))
  let F := coordTensor H.F p
  let G := coordTensor (actualOrientedDual o H.g H.F) p
  let L := coordTensor (actualOrientedDual o H.g K) p
  let A := a ∘ (extChartAt STModel p).symm
  let B := b ∘ (extChartAt STModel p).symm
  let W := writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p)
  have hW : MetricJetAt W x := actualOriginalKillingTwo_metricJet H p x hx
  have hK : MetricJetAt (coordTensor K p) x := by
    intro u v
    have hk : (fun y => coordTensor K p y u v) =ᶠ[𝓝 x] fun y => W y u v := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
      exact actualKillingTwo_is_exteriorOne H p y hy u v
    exact (hW u v).congr_of_eventuallyEq hk
  have hL : MetricJetAt L x :=
    actualOrientedDual_of_actualJet H.actualOutside_isOpen o H.g K H.g_smooth H.lorentz p x hx hd hK
  have hF : MetricJetAt F x := actualMetricJetAt H.F H.F_smooth p x hx
  have hG : MetricJetAt G x :=
    actualOrientedDual_metricJet H.actualOutside_isOpen o H.g H.F H.g_smooth H.F_smooth H.lorentz p x hx hd
  have dV (c : Ix4) : DifferentiableAt ℝ (fun y => V y c) x :=
    (axisRead c).differentiableAt.comp x ((H.norm_original_true_written_killing p hx).1.differentiableAt (by decide))
  have hF0 : dOne (contractTwo V F) x i j = 0 := by
    rw [cartanTwo V F x i j dV hF (coordTensor_skew H.F H.F_alt p),
      (actualStationaryTensor_lieClosed H H.F H.field_stationary H.F_smooth p x hx).2 i j]
    have hC (u : Ix4) : exteriorDerivative F x u i j = 0 := (H.equations p x hx).2.1 u i j
    simp only [hC,mul_zero,Finset.sum_const_zero,sub_zero]
  have hG0 : dOne (contractTwo V G) x i j = 0 := by
    rw [cartanTwo V G x i j dV hG
      (coordTensor_skew _ (actualOrientedDual_isAlternating o H.g H.F) p),
      actualOriginalDual_lie_zero H o p x hx hd i j]
    have hC (u : Ix4) : exteriorDerivative G x u i j = 0 :=
      actualDual_closed H.actualOutside_isOpen H.g H.F (actualOrientedDual o H.g H.F) H.equations
        (actualOrientedDual_on o H.g H.F H.lorentz) p x hx hd u i j
    simp only [hC,mul_zero,Finset.sum_const_zero,sub_zero]
  exact scalarTwistCorrection_closed (contractTwo V L) (contractTwo V F) (contractTwo V G) A B x i j
    (fun k => contractTwo_scalar_differentiable V L x k dV hL)
    (fun k => contractTwo_scalar_differentiable V F x k dV hF)
    (fun k => contractTwo_scalar_differentiable V G x k dV hG)
    (actualOriginalPrimitive_chartDerivative H H.F a p x hx ha).differentiableAt
    (actualOriginalPrimitive_chartDerivative H (actualOrientedDual o H.g H.F) b p x hx hb).differentiableAt
    (actualOriginalPrimitive_chart_contraction H H.F a p x hx ha)
    (actualOriginalPrimitive_chart_contraction H (actualOrientedDual o H.g H.F) b p x hx hb)
    hF0 hG0 (actualOriginalTwist_d_same_Maxwell H o p x hx hd i j)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.scalarTwistCorrection_closed
#print axioms EMClassification.Tod4.actualOriginalErnst_twist_closed_chart