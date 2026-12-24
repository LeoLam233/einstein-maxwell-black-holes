import TOD4_CORRECTED_KILLING_FORMS_R2
import TOD4_ERNST_REAL_NORM_CONTRACTION_R3

/-! Original Ernst contractions in the real chart: the two real
potentials are paired with the identical original Maxwell field and
its oriented dual. All formulas extend across f=0. -/
namespace EMClassification.Tod4
open Filter Function
open scoped BigOperators Topology ContDiff
noncomputable section

theorem contractTwo_corrected_actual
    (X : SpaceTimeModel → Ix4 → ℝ) (K F G : Cov2)
    (a b : SpaceTimeModel → ℝ) (x : SpaceTimeModel) (j : Ix4) :
    contractTwo X (correctedByTwo K (scalarCov2 a F) (scalarCov2 b G)) x j =
      contractTwo X K x j -
        2 * (a x*contractTwo X F x j + b x*contractTwo X G x j) := by
  unfold contractTwo correctedByTwo scalarCov2
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem chartPartial_ernstReal
    (f a b : SpaceTimeModel → ℝ) (x : SpaceTimeModel) (j : Ix4)
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    chartPartial (fun y => f y - a y^2 - b y^2) x j =
      chartPartial f x j - 2*(a x*chartPartial a x j + b x*chartPartial b x j) := by
  simp only [pow_two]
  rw [chartPartial_difference (fun y => f y-a y*a y) (fun y => b y*b y) x j
        (hf.sub (ha.mul ha)) (hb.mul hb),
    chartPartial_difference f (fun y => a y*a y) x j hf (ha.mul ha),
    chartPartial_product a a x j ha ha,chartPartial_product b b x j hb hb]
  ring

theorem originalErnst_contraction_real_imaginary
    (g : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (L F B : Cov2)
    (a b : SpaceTimeModel → ℝ) (x : SpaceTimeModel) (i : Ix4)
    (hConn : MetricConnectionAt g x) (hV : DifferentiableAt ℝ V x)
    (hK : normKillingNear g V x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hEla : contractTwo (fun y j => V y j) F x i = chartPartial a x i)
    (hMag : contractTwo (fun y j => V y j) B x i = chartPartial b x i) :
    let c := fun y j => V y j
    let f := writtenStationaryNorm g V
    contractTwo c (correctedByTwo (writtenKillingTwo g V) (scalarCov2 a F) (scalarCov2 b B)) x i =
      chartPartial (fun y => f y-(a y)^2-(b y)^2) x i ∧
    contractTwo c (correctedByTwo L (scalarCov2 a B) (scalarCov2 (fun y => -b y) F)) x i =
      contractTwo c L x i - 2*(a x*chartPartial b x i-b x*chartPartial a x i) := by
  dsimp only
  constructor
  · rw [contractTwo_corrected_actual,
      writtenStationaryNorm_d_equals_KillingContract g V x hConn hV hK i,
      hEla,hMag,chartPartial_ernstReal (writtenStationaryNorm g V) a b x i
        ((((hConn.B.differentiableAt (by decide)).clm_apply hV).clm_apply hV).neg) ha hb]
  · rw [contractTwo_corrected_actual,hEla,hMag]
    ring

theorem chartPartial_closedPotential_wedge
    (a b : SpaceTimeModel → ℝ) (x : SpaceTimeModel) (i j : Ix4)
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    dOne (fun y k => a y*chartPartial b y k-b y*chartPartial a y k) x i j =
      2*(chartPartial a x i*chartPartial b x j-chartPartial a x j*chartPartial b x i) := by
  have dA := ha.differentiableAt (by decide)
  have dB := hb.differentiableAt (by decide)
  have hPartial (f : SpaceTimeModel → ℝ) (hf : ContDiffAt ℝ 2 f x) (k : Ix4) :
      DifferentiableAt ℝ (fun y => chartPartial f y k) x :=
    (ContinuousLinearMap.apply ℝ ℝ (eAxis k)).differentiableAt.comp x
      ((hf.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero)
  unfold dOne
  rw [chartPartial_difference (fun y => a y*chartPartial b y j) (fun y => b y*chartPartial a y j)
        x i (dA.mul (hPartial _ hb j)) (dB.mul (hPartial _ ha j)),
    chartPartial_difference (fun y => a y*chartPartial b y i) (fun y => b y*chartPartial a y i)
        x j (dA.mul (hPartial _ hb i)) (dB.mul (hPartial _ ha i)),
    chartPartial_product a (fun y => chartPartial b y j) x i dA (hPartial _ hb j),
    chartPartial_product b (fun y => chartPartial a y j) x i dB (hPartial _ ha j),
    chartPartial_product a (fun y => chartPartial b y i) x j dA (hPartial _ hb i),
    chartPartial_product b (fun y => chartPartial a y i) x j dB (hPartial _ ha i),
    chartPartial_comm b x i j hb,chartPartial_comm a x i j ha]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.contractTwo_corrected_actual
#print axioms EMClassification.Tod4.originalErnst_contraction_real_imaginary
#print axioms EMClassification.Tod4.chartPartial_closedPotential_wedge