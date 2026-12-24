import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_HEIGHT_SLAB_GERM

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

def horizonAffineScreenVelocity (e : B) (u : ℝ) : ℝ × B :=
  (1,(-u) • e)

def horizonGraphHeightVector (e : B) (h : ℝ × B → ℝ)
    (z : (ℝ × B) × ℝ) : (ℝ × B) × ℝ :=
  (horizonAffineScreenVelocity e z.2,
    fderiv ℝ h z.1 (horizonAffineScreenVelocity e z.2))

/-- The actual affine slice field is selected on the original slice
    only. Its value and its local smooth extensions are independent
    of the chosen true height chart, by exact agreement of germs. -/
theorem horizon_actual_affine_slice_vector_from_local_height_germs
    (A : Set ((ℝ × B) × ℝ)) (e : B)
    (G : ∀ p ∈ A, HorizonActualSliceHeightGerm A p) :
    ∃ V : ((ℝ × B) × ℝ) → ((ℝ × B) × ℝ),
      (∀ p ∈ A, ∀ R : HorizonActualSliceHeightGerm A p,
        V p = horizonGraphHeightVector e R.h p) ∧
      ∀ p ∈ A, ∃ U ∈ 𝓝 p, ∃ W : ((ℝ × B) × ℝ) → ((ℝ × B) × ℝ),
        ContDiffAt ℝ 1 W p ∧ EqOn W V (A ∩ U) := by
  classical
  let V : ((ℝ × B) × ℝ) → ((ℝ × B) × ℝ) := fun p =>
    if hp : p ∈ A then horizonGraphHeightVector e (G p hp).h p else 0
  have hAgree (p : (ℝ × B) × ℝ) (hp : p ∈ A)
      (R : HorizonActualSliceHeightGerm A p) : V p = horizonGraphHeightVector e R.h p := by
    have h := R.same_height_fderiv_at_common_point (G p hp) hp R.mem_U R.mem_J
    simp only [V,dite_eq_left hp,horizonGraphHeightVector,h]
  refine ⟨V,hAgree,?_⟩
  intro p hp
  let R := G p hp
  let U := R.U ×ˢ R.J
  let W := horizonGraphHeightVector e R.h
  have hU : U ∈ 𝓝 p :=
    (R.open_U.prod R.open_J).mem_nhds ⟨R.mem_U,R.mem_J⟩
  have hh : ContDiffAt ℝ 1 (fun q : (ℝ × B) × ℝ => fderiv ℝ R.h q.1) p :=
    ((R.hC.fderiv_of_isOpen R.open_U (by norm_num : (1:WithTop ENat)+1 ≤ 2)).contDiffAt
      (R.open_U.mem_nhds R.mem_U)).comp p contDiffAt_fst
  have hK : ContDiffAt ℝ 1 (fun q : (ℝ × B) × ℝ => horizonAffineScreenVelocity e q.2) p :=
    contDiffAt_const.prodMk (contDiffAt_snd.neg.smul contDiffAt_const)
  have hW : ContDiffAt ℝ 1 W p := hK.prodMk (hh.clm_apply hK)
  refine ⟨U,hU,W,hW,?_⟩
  intro q hq
  have h := R.same_height_fderiv_at_common_point (G q hq.1) hq.1 hq.2.1 hq.2.2
  simp only [W,V,dite_eq_left hq.1,horizonGraphHeightVector,h]

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_slice_vector_from_local_height_germs