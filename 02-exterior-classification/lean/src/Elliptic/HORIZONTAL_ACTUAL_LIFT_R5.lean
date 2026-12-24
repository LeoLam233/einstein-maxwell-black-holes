import TOD4_REAL_GRAPH_CONORMAL

/-! C30R `lifts` and `horiz`: pull a real horizontal lift through the
actual pointwise stationary metric transform. The output depends only
on the genuine original g, T and section tangent, not on any local
choice of primitive for Θ. -/
namespace EMClassification.Tod4
open Set
open scoped Manifold
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

def actualRankLift (x : M) (T : TVec x) (w : TVec x →L[ℝ] ℝ) (D : ℝ)
    (U : TVec x) : TVec x := U+(w U/D) • T

def originalHorizontalLift (g : MetricField M) (x : M) (T : TVec x)
    (w : TVec x →L[ℝ] ℝ) (a D ell q : ℝ) (U : TVec x) : TVec x :=
  U+((-ell*(D/q)*g x T U - w U)/a) • (a • T)

theorem actualRankLift_originalStationary
    (x : M) (T : TVec x) (w : TVec x →L[ℝ] ℝ) (D a : ℝ)
    (hD : D ≠ 0) (hw : w T = 1-D) :
    actualRankLift x T w D (a • T) = (a/D) • T := by
  unfold actualRankLift
  simp only [map_smul,smul_eq_mul,hw,← add_smul]
  congr 1
  field_simp
  ring

theorem actualRankLift_originalHorizontal
    (g : MetricField M) (x : M) (T : TVec x) (w : TVec x →L[ℝ] ℝ)
    (a D ell q : ℝ) (U : TVec x) (ha : a ≠ 0) (hD : D ≠ 0) (hq : q ≠ 0)
    (hw : w T = 1-D) :
    actualRankLift x T w D (originalHorizontalLift g x T w a D ell q U) =
      U-(ell/q*g x T U) • T := by
  let z := g x T U
  let d := -ell*(D/q)*z-w U
  have hLift : originalHorizontalLift g x T w a D ell q U = U+d • T := by
    unfold originalHorizontalLift
    rw [smul_smul,div_mul_cancel₀ _ ha]
  rw [hLift,actualRankLift,map_add,map_smul,smul_eq_mul,hw,add_assoc,←add_smul]
  conv_rhs => rw [sub_eq_add_neg,← neg_smul]
  apply congrArg (fun b : ℝ => U + b • T)
  change d+(w U+d*(1-D))/D = -(ell/q*z)
  unfold d
  field_simp
  ring

theorem trueHorizontalMetric_choiceFree
    (g : MetricField M) (hLor : LorentzSignature g) (x : M) (T U V : TVec x)
    (w : TVec x →L[ℝ] ℝ) (a D ell q f : ℝ)
    (ha : a ≠ 0) (hD : D ≠ 0) (hq : q ≠ 0) (hf : g x T T = -f)
    (hqf : q=1-ell*f) (hw : w T = 1-D) :
    let E := fun U => originalHorizontalLift g x T w a D ell q U
    let P := actualRankLift x T w D
    D*g x (P (E U)) (P (E V)) =
      D*(g x U V - (ell*(2-ell*f)/q^2)*(g x T U)*(g x T V)) ∧
    D*g x (P (a • T)) (P (E U)) = (a/q)*g x T U := by
  dsimp only
  rw [actualRankLift_originalHorizontal g x T w a D ell q U ha hD hq hw,
    actualRankLift_originalHorizontal g x T w a D ell q V ha hD hq hw,
    actualRankLift_originalStationary x T w D a hD hw]
  have hsym : g x U T = g x T U := actualMetric_symmetry g hLor x U T
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hf,hsym]
  constructor
  · apply congrArg (fun r : ℝ => D*r)
    field_simp
    rw [hqf]
    ring
  · field_simp
    rw [hqf]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualRankLift_originalStationary
#print axioms EMClassification.Tod4.actualRankLift_originalHorizontal
#print axioms EMClassification.Tod4.trueHorizontalMetric_choiceFree
