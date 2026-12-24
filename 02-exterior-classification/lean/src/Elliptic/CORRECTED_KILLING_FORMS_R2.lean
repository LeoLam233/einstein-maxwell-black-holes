import TOD4_CARTAN_TWO_R3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! C30R `eq:closed`: the real/imaginary equations of the corrected
Killing two-form. The two real fields are the same F and signed *F,
and the two signs arise from multiplication by the conjugate potential.
The geometric d*dt0 and Einstein–Maxwell wedge identities are separate
physical premises to be discharged by the original fields. -/
namespace EMClassification.Tod4
open scoped BigOperators ContDiff
noncomputable section

theorem chartPartial_product (a b : SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (i : Ix4)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    chartPartial (fun y => a y * b y) x i =
      chartPartial a x i * b x + a x * chartPartial b x i := by
  let P := fun L : SpaceTimeModel →L[ℝ] ℝ => L (eAxis i)
  have h := congrArg P (fderiv_fun_mul ha hb)
  dsimp only [P] at h
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  calc
    _ = _ := h
    _ = _ := by unfold chartPartial; ring

theorem chartPartial_difference (a b : SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (i : Ix4)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    chartPartial (fun y => a y - b y) x i =
      chartPartial a x i - chartPartial b x i := by
  unfold chartPartial
  rw [fderiv_fun_sub ha hb, sub_apply]

theorem chartPartial_comm (a : SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (i j : Ix4) (h : ContDiffAt ℝ 2 a x) :
    chartPartial (fun y => chartPartial a y j) x i =
      chartPartial (fun y => chartPartial a y i) x j := by
  have hC : ContDiffAt ℝ 1 (fderiv ℝ a) x := h.fderiv_right (m:=1) (by decide)
  have hD := hC.differentiableAt one_ne_zero
  let Q := fderiv ℝ (fderiv ℝ a) x
  have hP (i j : Ix4) : chartPartial (fun y => chartPartial a y j) x i =
      Q (eAxis i) (eAxis j) :=
    congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L (eAxis i))
      ((ContinuousLinearMap.apply ℝ ℝ (eAxis j)).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  rw [hP i j, hP j i]
  exact (h.isSymmSndFDerivAt (by simp)) (eAxis i) (eAxis j)

theorem exteriorDerivative_dOne (A : CoordOne) (x : SpaceTimeModel)
    (hA : ∀ i, ContDiffAt ℝ 2 (fun y => A y i) x) (i j k : Ix4) :
    exteriorDerivative (fun y => fun a b => dOne A y a b) x i j k = 0 := by
  have hP (a b : Ix4) : DifferentiableAt ℝ (fun y => chartPartial (fun z => A z a) y b) x := by
    have hD : ContDiffAt ℝ 1 (fderiv ℝ (fun y => A y a)) x := (hA a).fderiv_right (m:=1) (by decide)
    exact (ContinuousLinearMap.apply ℝ ℝ (eAxis b)).differentiableAt.comp x
      (hD.differentiableAt one_ne_zero)
  unfold exteriorDerivative dOne
  rw [chartPartial_difference _ _ _ _ (hP k j) (hP j k),
    chartPartial_difference _ _ _ _ (hP i k) (hP k i),
    chartPartial_difference _ _ _ _ (hP j i) (hP i j)]
  rw [chartPartial_comm (fun y => A y k) x i j (hA k),
    chartPartial_comm (fun y => A y i) x j k (hA i),
    chartPartial_comm (fun y => A y j) x k i (hA j)]
  ring

def scalarCov2 (a : SpaceTimeModel → ℝ) (B : Cov2) : Cov2 :=
  fun x i j => a x * B x i j

def oneTwoWedge (A : CoordOne) (B : Cov2) (x : SpaceTimeModel) (i j k : Ix4) : ℝ :=
  A x i * B x j k + A x j * B x k i + A x k * B x i j

def scalarGradient (a : SpaceTimeModel → ℝ) : CoordOne :=
  fun x i => chartPartial a x i

theorem exteriorDerivative_scalarCov2 (a : SpaceTimeModel → ℝ) (B : Cov2)
    (x : SpaceTimeModel) (ha : DifferentiableAt ℝ a x)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x) (i j k : Ix4) :
    exteriorDerivative (scalarCov2 a B) x i j k =
      oneTwoWedge (scalarGradient a) B x i j k + a x * exteriorDerivative B x i j k := by
  unfold exteriorDerivative scalarCov2 oneTwoWedge scalarGradient
  rw [chartPartial_product a (fun y => B y j k) x i ha (hB j k),
    chartPartial_product a (fun y => B y k i) x j ha (hB k i),
    chartPartial_product a (fun y => B y i j) x k ha (hB i j)]
  ring

def correctedByTwo (K P Q : Cov2) : Cov2 :=
  fun x i j => K x i j - 2 * (P x i j + Q x i j)

private theorem chartPartial_constMul (c : ℝ) (f : SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (i : Ix4) (hf : DifferentiableAt ℝ f x) :
    chartPartial (fun y => c * f y) x i = c * chartPartial f x i := by
  rw [chartPartial_product (fun _ => c) f x i (differentiableAt_const c) hf]
  simp [chartPartial]

private theorem chartPartial_sum (a b : SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (i : Ix4)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    chartPartial (fun y => a y + b y) x i =
      chartPartial a x i + chartPartial b x i := by
  unfold chartPartial
  rw [fderiv_fun_add ha hb, add_apply]

theorem exteriorDerivative_correctedByTwo (K P Q : Cov2) (x : SpaceTimeModel)
    (hK : ∀ i j, DifferentiableAt ℝ (fun y => K y i j) x)
    (hP : ∀ i j, DifferentiableAt ℝ (fun y => P y i j) x)
    (hQ : ∀ i j, DifferentiableAt ℝ (fun y => Q y i j) x)
    (i j k : Ix4) :
    exteriorDerivative (correctedByTwo K P Q) x i j k =
      exteriorDerivative K x i j k -
        2 * (exteriorDerivative P x i j k + exteriorDerivative Q x i j k) := by
  have hp (a b c : Ix4) : chartPartial (fun y => correctedByTwo K P Q y a b) x c =
      chartPartial (fun y => K y a b) x c - 2 *
        (chartPartial (fun y => P y a b) x c + chartPartial (fun y => Q y a b) x c) := by
    let A : SpaceTimeModel → ℝ := fun y => K y a b
    let B : SpaceTimeModel → ℝ := fun y => P y a b
    let C : SpaceTimeModel → ℝ := fun y => Q y a b
    have hs : DifferentiableAt ℝ (fun y => B y + C y) x := (hP a b).add (hQ a b)
    change chartPartial (fun y => A y - 2 * (B y + C y)) x c =
      chartPartial A x c - 2 * (chartPartial B x c + chartPartial C x c)
    rw [chartPartial_difference A (fun y => 2 * (B y+C y)) x c (hK a b) (hs.const_mul 2),
      chartPartial_constMul 2 (fun y => B y+C y) x c hs, chartPartial_sum B C x c (hP a b) (hQ a b)]
  unfold exteriorDerivative
  rw [hp j k i, hp k i j, hp i j k]
  ring

/-- The real and imaginary corrected fields close on the same coordinate
entries, once the actual Killing and Einstein–Maxwell identities are
fed in. In particular the two wedge signs are opposite in the
imaginary channel and both positive in the real channel. -/
theorem correctedKillingFields_closed
    (K L F G : Cov2) (a b : SpaceTimeModel → ℝ) (x : SpaceTimeModel)
    (Rstar : Ix4 → Ix4 → Ix4 → ℝ)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hK : ∀ i j, DifferentiableAt ℝ (fun y => K y i j) x)
    (hL : ∀ i j, DifferentiableAt ℝ (fun y => L y i j) x)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x)
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x)
    (i j k : Ix4)
    (hK0 : exteriorDerivative K x i j k = 0)
    (hL0 : exteriorDerivative L x i j k = 2 * Rstar i j k)
    (hF0 : exteriorDerivative F x i j k = 0)
    (hG0 : exteriorDerivative G x i j k = 0)
    (hr : oneTwoWedge (scalarGradient a) F x i j k +
      oneTwoWedge (scalarGradient b) G x i j k = 0)
    (hi : oneTwoWedge (scalarGradient a) G x i j k -
      oneTwoWedge (scalarGradient b) F x i j k = Rstar i j k) :
    exteriorDerivative (correctedByTwo K (scalarCov2 a F) (scalarCov2 b G)) x i j k = 0 ∧
    exteriorDerivative (correctedByTwo L (scalarCov2 a G) (scalarCov2 (fun y => -b y) F))
      x i j k = 0 := by
  have hfa (i j : Ix4) : DifferentiableAt ℝ (fun y => scalarCov2 a F y i j) x :=
    ha.mul (hF i j)
  have hgb (i j : Ix4) : DifferentiableAt ℝ (fun y => scalarCov2 b G y i j) x :=
    hb.mul (hG i j)
  have hga (i j : Ix4) : DifferentiableAt ℝ (fun y => scalarCov2 a G y i j) x :=
    ha.mul (hG i j)
  have hfn (i j : Ix4) : DifferentiableAt ℝ (fun y => scalarCov2 (fun z => -b z) F y i j) x :=
    hb.neg.mul (hF i j)
  have hneg : oneTwoWedge (scalarGradient (fun y => -b y)) F x i j k =
      -oneTwoWedge (scalarGradient b) F x i j k := by
    simp only [oneTwoWedge, scalarGradient, chartPartial, fderiv_fun_neg, neg_apply]
    ring
  constructor
  · rw [exteriorDerivative_correctedByTwo _ _ _ _ hK hfa hgb,
      exteriorDerivative_scalarCov2 _ _ _ ha hF, exteriorDerivative_scalarCov2 _ _ _ hb hG,
      hK0, hF0, hG0]
    linarith only [hr]
  · rw [exteriorDerivative_correctedByTwo _ _ _ _ hL hga hfn,
      exteriorDerivative_scalarCov2 _ _ _ ha hG,
      exteriorDerivative_scalarCov2 (fun z => -b z) F x (show DifferentiableAt ℝ (fun z => -b z) x from hb.neg) hF,
      hL0, hG0, hF0, hneg]
    linarith only [hi]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.chartPartial_comm
#print axioms EMClassification.Tod4.exteriorDerivative_dOne
#print axioms EMClassification.Tod4.exteriorDerivative_scalarCov2

#print axioms EMClassification.Tod4.correctedKillingFields_closed