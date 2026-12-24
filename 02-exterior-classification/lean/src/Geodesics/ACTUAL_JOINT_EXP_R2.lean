import GEODESIC_ACTUAL_IVP_VARIATION_R2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
open GeodesicPath
noncomputable section
namespace ActualChartIVP
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel} (A : ActualChartIVP G O z)

def domain : Set GeodesicState := geodesicStateScale A.T⁻¹ ⁻¹' A.U

theorem domain_open : IsOpen A.domain := A.isOpen.preimage (geodesicStateScale A.T⁻¹).continuous

theorem rescale_zero (x : SpaceTimeModel) :
    geodesicStateScale A.T⁻¹ (x,0) = (x,0) := by
  simp [geodesicStateScale_apply]

theorem domain_mem : (z,0) ∈ A.domain := by
  change geodesicStateScale A.T⁻¹ (z,0) ∈ A.U
  rw [A.rescale_zero]
  exact A.mem

/-- Write the geodesic with the input velocity itself on unit time,
not a geodesic with an unrecorded time scale. -/
def unitArc (x : GeodesicState) (t : ℝ) : GeodesicState :=
  geodesicStateScale A.T (A.arc (geodesicStateScale A.T⁻¹ x) (A.T*t))

theorem unitArc_zero (x : GeodesicState) : A.unitArc x 0 = x := by
  simp only [unitArc,mul_zero,A.arc_zero,geodesicStateScale_apply,
    smul_inv_smul₀ A.pos.ne']

theorem unitArc_true {x : GeodesicState} (hx : x ∈ A.domain) :
    TrueGeodesicArc G O (A.unitArc x) (Icc (-1) 1) := by
  apply trueGeodesicArc_scale G O _ _ _ A.T (A.arc_true hx)
  intro t ht
  exact ⟨by simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left ht.1 A.pos.le,
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 A.pos.le⟩

def finalTime : TimeBox A.T := ⟨A.T,neg_le_self A.pos.le,le_rfl⟩

def exp (x : GeodesicState) : SpaceTimeModel :=
  (A.sol (geodesicStateScale A.T⁻¹ x) A.finalTime).1

def joint (x : GeodesicState) : GeodesicState := (x.1,A.exp x)

theorem unitArc_one {x : GeodesicState} (hx : x ∈ A.domain) :
    (A.unitArc x 1).1 = A.exp x := by
  rw [unitArc,mul_one,geodesicStateScale_apply]
  have he := congrArg Prod.fst (A.arc_eq_sol hx A.finalTime)
  exact he

theorem joint_rest : A.joint (z,0) = (z,z) := by
  rw [joint,exp,A.rescale_zero,A.rest]
  rfl

theorem joint_regular {x : GeodesicState} (hx : x ∈ A.domain) :
    ContDiffAt ℝ (1+1) A.joint x := by
  let S := geodesicStateScale A.T⁻¹
  have hu : ContDiffAt ℝ (1+1) (A.sol ∘ S) x :=
    (A.regular (S x) hx).comp x S.contDiff.contDiffAt
  have hv := (evaluatePathCLM A.finalTime).contDiff.contDiffAt.comp x hu
  exact contDiffAt_fst.prodMk hv.fst

def shear : GeodesicState ≃L[ℝ] GeodesicState := by
  let P := ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  let Q := ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel
  refine ContinuousLinearEquiv.equivOfInverse (P.prod (P + Q)) (P.prod (Q - P)) ?_ ?_
  · intro w
    change (w.1,w.1 + w.2 - w.1) = w
    rw [add_sub_cancel_left]
  · intro w
    change (w.1,w.1 + (w.2 - w.1)) = w
    rw [add_comm,sub_add_cancel]

theorem joint_deriv_rest :
    HasFDerivAt A.joint (shear : GeodesicState →L[ℝ] GeodesicState) (z,0) := by
  let S := geodesicStateScale A.T⁻¹
  let F := ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  let E := evaluatePathCLM (E:=GeodesicState) A.finalTime
  let D := fderiv ℝ A.sol (z,0)
  have hD : HasFDerivAt A.sol D (S (z,0)) := by
    rw [show S (z,0) = (z,0) from A.rescale_zero z]
    exact ((A.regular _ A.mem).differentiableAt (by decide)).hasFDerivAt
  have hX : HasFDerivAt A.joint (F.prod (F.comp (E.comp (D.comp S)))) (z,0) :=
    F.hasFDerivAt.prodMk (F.hasFDerivAt.comp (z,0)
      (E.hasFDerivAt.comp (z,0) (hD.comp (z,0) S.hasFDerivAt)))
  have he : F.prod (F.comp (E.comp (D.comp S))) =
      (shear : GeodesicState →L[ℝ] GeodesicState) := by
    apply ContinuousLinearMap.ext
    intro w
    change (w.1,(fderiv ℝ A.sol (z,0) (S w) A.finalTime).1) = (w.1,w.1 + w.2)
    rw [A.variation_rest]
    change (w.1,w.1 + A.T • (A.T⁻¹ • w.2)) = (w.1,w.1 + w.2)
    rw [smul_inv_smul₀ A.pos.ne']
  exact he ▸ hX

/-- A genuine joint normal inverse at the diagonal, obtained from
the original geodesic family and the computed linearized equation. -/
theorem joint_ift :
    ∃ e : OpenPartialHomeomorph GeodesicState GeodesicState,
      (∀ w, e w = A.joint w) ∧ (z,0) ∈ e.source ∧ (z,z) ∈ e.target ∧
      ContDiffAt ℝ (1+1) e.symm (z,z) := by
  have h := A.joint_regular A.domain_mem
  have hd := A.joint_deriv_rest
  let e := h.toOpenPartialHomeomorph A.joint hd (by decide)
  refine ⟨e,fun _ => rfl,h.mem_toOpenPartialHomeomorph_source hd (by decide),?_,?_⟩
  · rw [←A.joint_rest]
    exact h.image_mem_toOpenPartialHomeomorph_target hd (by decide)
  · rw [←A.joint_rest]
    exact h.to_localInverse hd (by decide)

end ActualChartIVP
end
end EMClassification
#print axioms EMClassification.ActualChartIVP.domain_mem
#print axioms EMClassification.ActualChartIVP.unitArc_zero
#print axioms EMClassification.ActualChartIVP.unitArc_true
#print axioms EMClassification.ActualChartIVP.unitArc_one
#print axioms EMClassification.ActualChartIVP.joint_regular
#print axioms EMClassification.ActualChartIVP.joint_deriv_rest
#print axioms EMClassification.ActualChartIVP.joint_ift
