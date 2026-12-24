import TOD2_NORM_FRAME_TRANSPORT_R3
import TOD2_NORM_ACTUAL_WEINGARTEN
import TOD2_NORM_ACTUAL_CUT_SHAPE_R2

/-! The moving frame on the original cut uses its coordinate
tangents and its true unit future normal. It need not be smoothly
orthonormalized just to differentiate the Killing components;
the signed h-block is controlled independently by AF. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 5500000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normCutWrittenFrame (j N : E→F) (y : E) (a : Ix4) : F :=
  Fin.cases (N y) (fun i=>fderiv ℝ j y (endUnitAxis i)) a

theorem norm_cut_written_frame_derivative (G : Cov2) (j N : E→F) (h K : SpatialCov2)
    (x v : E) (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (hinv : IsUnit (h x).det)
    (split : ∀U V,immersionSecond G j x U V=
      (fderiv ℝ j x) (normCutIntrinsicGamma h x U V)+endMatrixPair (K x) U V • N x)
    (orth : ∀ᶠ y in 𝓝 x,∀V,chartB G (j y) (N y) (fderiv ℝ j y V)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (N y)= -1) :
    normCutPullNabla G j (fun y=>normCutWrittenFrame j N y 0) x v=
        (fderiv ℝ j x) (normCutShapeOperator h K x v) ∧
    ∀ i : Ix3,normCutPullNabla G j (fun y=>normCutWrittenFrame j N y i.succ) x v=
        (fderiv ℝ j x) (normCutIntrinsicGamma h x v (endUnitAxis i))+
          endMatrixPair (K x) v (endUnitAxis i) • N x := by
  have eK (U V : E) : endMatrixPair (K x) U V=
      -chartB G (j x) (N x) (immersionSecond G j x U V) := by
    rw [split U V,map_add,map_smul,smul_eq_mul,orth.self_of_nhds,unit.self_of_nhds]
    ring
  constructor
  · exact norm_cut_actual_Weingarten_in_original_frame G j N h K x v M hj hN eh hinv eK orth unit
  · intro i
    let e := endUnitAxis i
    change normCutPullNabla G j (fun y=>fderiv ℝ j y e) x v=_
    have J := (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
    have h := (norm_cut_line_derivative (fderiv ℝ j) (A:=v) J).clm_apply (hasDerivAt_const (0:ℝ) e)
    simp only [map_zero,add_zero] at h
    have q := (norm_cut_line_derivative (fun y=>fderiv ℝ j y e) (A:=v)
      (J.clm_apply (differentiableAt_const e))).unique h
    unfold normCutPullNabla
    rw [q,←immersionSecond_apply G j x v e,split]

def normCutKillingComponent (G : Cov2) (j N : E→F) (T : F→F) (y : E) (a : Ix4) : ℝ :=
  chartB G (j y) (T (j y)) (normCutWrittenFrame j N y a)

def normCutKillingSkew (G : Cov2) (j N : E→F) (T : F→F) (y : E) (a b : Ix4) : ℝ :=
  chartB G (j y) (normChartNabla G T (j y) (normCutWrittenFrame j N y a))
    (normCutWrittenFrame j N y b)

theorem norm_cut_actual_Killing_component_first_derivatives
    (G : Cov2) (j N : E→F) (T : F→F)
    (x : E) (i : Ix3) (a b : Ix4) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : DifferentiableAt ℝ N x)
    (hT : ContDiffAt ℝ (1+1) T (j x)) (kill : normKillingNear G T (j x)) :
    let A := fun y=>normCutWrittenFrame j N y a
    let B := fun y=>normCutWrittenFrame j N y b
    let u := endUnitAxis i
    let U := fderiv ℝ j x u
    let g := chartB G (j x)
    let D (V : E→F) := normCutPullNabla G j V x u
    let R Z W Q := g (normChartCurvature G (j x) Z W (T (j x))) Q
    fderiv ℝ (fun y=>normCutKillingComponent G j N T y a) x u =
      normCutKillingSkew G j N T x i.succ a+g (T (j x)) (D A) ∧
    fderiv ℝ (fun y=>normCutKillingSkew G j N T y a b) x u =
      (R U (A x) (B x)-R (A x) (B x) U+R (B x) U (A x))/2+
      g (normChartNabla G T (j x) (D A)) (B x)+
      g (normChartNabla G T (j x) (A x)) (D B) := by
  dsimp only
  have D (k : Ix4) : DifferentiableAt ℝ (fun y=>normCutWrittenFrame j N y k) x := by
    refine Fin.cases ?_ (fun m=>?_) k
    · exact hN
    · exact (((hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).clm_apply
        (differentiableAt_const (endUnitAxis m)))
  constructor
  · exact norm_cut_component_transport_first G j _ T x _ M (hj.differentiableAt (by decide))
      (hT.differentiableAt (by decide)) (D a)
  · have q := norm_cut_component_transport_second G j (fun y=>normCutWrittenFrame j N y a)
      (fun y=>normCutWrittenFrame j N y b) T x (endUnitAxis i) M
      (hj.differentiableAt (by decide)) hT (D a) (D b)
    unfold normCutKillingSkew
    rw [q]
    have r := norm_actual_killing_transport M hT kill (fderiv ℝ j x (endUnitAxis i))
      (normCutWrittenFrame j N x a) (normCutWrittenFrame j N x b)
    linarith only [r]

end
end EMClassification
#print axioms EMClassification.norm_cut_written_frame_derivative
#print axioms EMClassification.norm_cut_actual_Killing_component_first_derivatives

