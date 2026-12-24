import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

def affineHeightSlot (z : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (z • ContinuousLinearMap.snd ℝ ℝ ℝ)

def movingBoxIntegrand (W : ℝ × ℝ → ℝ) (l : ℝ) (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  (p.2-l) * W (p.1,l+(p.2-l)*z)

theorem affineHeightSlot_apply (z : ℝ) (p : ℝ × ℝ) :
    affineHeightSlot z p = (p.1,z*p.2) := rfl

theorem movingBoxIntegrand_hasFDeriv {W : ℝ × ℝ → ℝ} {l z : ℝ} {p : ℝ × ℝ}
    (hW : DifferentiableAt ℝ W (p.1,l+(p.2-l)*z)) :
    HasFDerivAt (fun x => movingBoxIntegrand W l x z)
      (W (p.1,l+(p.2-l)*z) • (ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (p.2-l) • (fderiv ℝ W (p.1,l+(p.2-l)*z)).comp (affineHeightSlot z)) p := by
  have hA : HasFDerivAt (fun q : ℝ × ℝ => (q.1,l+(q.2-l)*z)) (affineHeightSlot z) p := by
    have he : (fun q : ℝ × ℝ => (q.1,l+(q.2-l)*z)) =
      (fun q => ((0:ℝ),l-l*z) + affineHeightSlot z q) := by
      funext q
      rw [affineHeightSlot_apply]
      exact Prod.ext (by simp) (by change _ = (l-l*z)+z*q.2; ring)
    rw [he]
    exact (affineHeightSlot z).hasFDerivAt.const_add _
  have hR : HasFDerivAt (fun q : ℝ × ℝ => q.2-l) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const l
  have h := hR.mul (hW.hasFDerivAt.comp p hA)
  change HasFDerivAt (fun x => movingBoxIntegrand W l x z)
    ((p.2-l) • (fderiv ℝ W (p.1,l+(p.2-l)*z)).comp (affineHeightSlot z) +
      W (p.1,l+(p.2-l)*z) • (ContinuousLinearMap.snd ℝ ℝ ℝ)) p at h
  rwa [add_comm] at h

theorem movingBoxIntegrand_deriv_apply {W : ℝ × ℝ → ℝ} {l z : ℝ}
    (p : ℝ × ℝ) (v : ℝ) (hW : DifferentiableAt ℝ W (p.1,l+(p.2-l)*z)) :
    fderiv ℝ (fun q => movingBoxIntegrand W l q z) p (1,v) =
      (p.2-l) * fderiv ℝ W (p.1,l+(p.2-l)*z) (1,0) +
      v * (W (p.1,l+(p.2-l)*z) +
        (p.2-l) * z * fderiv ℝ W (p.1,l+(p.2-l)*z) (0,1)) := by
  rw [(movingBoxIntegrand_hasFDeriv hW).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,affineHeightSlot_apply]
  let L := fderiv ℝ W (p.1,l+(p.2-l)*z)
  change W (p.1,l+(p.2-l)*z) * v + (p.2-l) * L (1,z*v) = _
  have he : ((1:ℝ),z*v) = (1,0) + (z*v) • ((0:ℝ),1) := by
    exact Prod.ext (by simp) (by simp)
  rw [he,map_add,map_smul,smul_eq_mul]
  ring

end
end EMClassification

#print axioms EMClassification.affineHeightSlot_apply
#print axioms EMClassification.movingBoxIntegrand_hasFDeriv
#print axioms EMClassification.movingBoxIntegrand_deriv_apply
