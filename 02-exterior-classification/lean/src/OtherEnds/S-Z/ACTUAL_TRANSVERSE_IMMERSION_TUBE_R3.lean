import TOD6_OTHER_END_ACTUAL_CUT_TRANSVERSE_AXIS_FRAME
import Mathlib.Analysis.Calculus.FDeriv.Prod
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The selected true null tangent is used only as a transverse direction
for a local product; its second inverse coordinate defines the SAME cut. -/
theorem other_end_actual_transverse_immersion_produces_smooth_tube
    (c : E → V) (x : E) (hc : ContDiffAt ℝ ∞ c x)
    (k : V) (hInj : Injective (fderiv ℝ c x))
    (hk : ∀ y : E, fderiv ℝ c x y ≠ k)
    (hDim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ V) :
    ∃ K : OpenPartialHomeomorph (E × ℝ) V, (x,0) ∈ K.source ∧
      (∀ z, K z = c z.1 + z.2 • k) ∧ ContDiffAt ℝ ∞ K.symm (c x) := by
  let L := fderiv ℝ c x
  obtain ⟨B,hB⟩ := other_end_original_cut_tangent_plus_transverse_axis_equiv L hInj k hk hDim
  let q : E × ℝ := (x,0)
  let G := fun z : E × ℝ => c z.1 + z.2 • k
  have hG : ContDiffAt ℝ ∞ G q :=
    (hc.comp q contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  let D : (E × ℝ) →L[ℝ] V :=
    L.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight k
  have hD : HasFDerivAt G D q :=
    ((hc.differentiableAt (by simp)).hasFDerivAt.comp q (f:=Prod.fst)
      (hasFDerivAt_fst (p:=q))).add ((hasFDerivAt_snd (p:=q)).smul_const k)
  have hLad : D = B.toContinuousLinearMap := by
    apply DFunLike.ext
    intro z
    exact (hB z).symm
  have hGD : HasFDerivAt G B.toContinuousLinearMap q := hLad ▸ hD
  have hGq : G q = c x := by simp [G,q]
  let K := hG.toOpenPartialHomeomorph G hGD (by simp)
  have hs : q ∈ K.source := hG.mem_toOpenPartialHomeomorph_source hGD (by simp)
  have hK : ∀ z, K z = G z := fun _ => rfl
  have hInv : ContDiffAt ℝ ∞ K.symm (c x) := by
    rw [←hGq]
    exact hG.to_localInverse hGD (by simp)
  exact ⟨K,hs,hK,hInv⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_transverse_immersion_produces_smooth_tube
