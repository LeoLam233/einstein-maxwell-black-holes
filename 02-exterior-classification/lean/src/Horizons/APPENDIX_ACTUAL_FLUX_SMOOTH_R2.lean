import TOD6_HORIZON_APPENDIX_ACTUAL_FLUX_ADAPTER_R2
import TOD6_HORIZON_APPENDIX_ACTUAL_COEFFICIENT_SMOOTH

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_appendix_actual_flux_contDiffOn
    (G : Cov2) {K : Set (SpaceModel × ℝ)}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun Q : SpaceModel × ℝ => horizonPhysicalGraphA G Q.1 i Q.2 j) K)
    (hC : ∀ i, ContDiffOn ℝ ∞ (fun Q : SpaceModel × ℝ => horizonPhysicalGraphC G Q.1 i Q.2) K)
    (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun J => horizonAppendixActualFlux G J i)
      ((fun J : SpaceModel × ℝ × SpaceModel => (J.1,J.2.1)) ⁻¹' K) := by
  let π := fun J : SpaceModel × ℝ × SpaceModel => (J.1,J.2.1)
  let D := π ⁻¹' K
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hMap : MapsTo π D K := fun _ hx => hx
  have hP (j : Fin 3) : ContDiff ℝ ∞ (fun J : SpaceModel × ℝ × SpaceModel => J.2.2 j) :=
    (show SpaceModel →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Fin 3 => ℝ) j).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hs (j : Fin 3) : ContDiffOn ℝ ∞
      (fun J : SpaceModel × ℝ × SpaceModel => horizonPhysicalGraphA G J.1 i J.2.1 j * J.2.2 j) D :=
    ((hA i j).comp hπ.contDiffOn hMap).mul (hP j).contDiffOn
  have h := (((hs 0).add (hs 1)).add (hs 2)).add ((hC i).comp hπ.contDiffOn hMap)
  apply h.congr
  intro J _
  unfold horizonAppendixActualFlux
  simp only [Fin.sum_univ_three]; rfl

end
end EMClassification
#print axioms EMClassification.horizon_appendix_actual_flux_contDiffOn
