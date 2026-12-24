import TOD6_HORIZON_GENERATOR_TUBE_NULL_CROSS_EXACT_R2
import GEODESIC_ACTUAL_AFFINE_TIME_SCALE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Read the actual radial geodesic equation as the vanishing of
the acceleration of the original tube immersion, not as an extra
condition on its pulled metric. -/
theorem horizon_actual_tube_radial_geodesic_pays_immersion_affine_slot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Cov2) (ψ : E → SpaceTimeModel) (x n : E)
    (q : ℝ → GeodesicState) (U : Set ℝ) (hU : IsOpen U)
    {O : Set SpaceTimeModel} (h0 : (0:ℝ) ∈ U) (hq : TrueGeodesicArc G O q U)
    (hψ : ContDiffAt ℝ (1+1) ψ x)
    (hRead : EqOn (fun r => ψ (x+r • n)) (fun r => (q r).1) U)
    (hDiff : ∀ r ∈ U, DifferentiableAt ℝ ψ (x+r • n)) :
    immersionA G ψ x n = 0 := by
  let F := fun r : ℝ => x+r • n
  have hF (r : ℝ) : HasDerivAt F n r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const n).const_add x
  have hF₀ : F 0 = x := by simp only [F,zero_smul,add_zero]
  have hVel (r : ℝ) (hr : r ∈ U) : fderiv ℝ ψ (F r) n = (q r).2 := by
    have h := (hDiff r hr).hasFDerivAt.comp_hasDerivAt r (hF r)
    have he : (fun s => (q s).1) =ᶠ[𝓝 r] ψ ∘ F :=
      (hU.eventually_mem hr).mono (fun s hs => (hRead hs).symm)
    exact (h.congr_of_eventuallyEq he).unique (hq.position_jet hr)
  have hDD : ContDiffAt ℝ 1 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ ψ) x := hDD.differentiableAt (by norm_num)
  have hLine := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hF 0) hF₀.symm
  have h₁ : HasDerivAt (fun r => fderiv ℝ ψ (F r) n)
      (fderiv ℝ (fderiv ℝ ψ) x n n) 0 := by
    simpa only [Function.comp_apply,map_zero,add_zero] using hLine.clm_apply (hasDerivAt_const 0 n)
  have hx : (q 0).1 = ψ x := by simpa only [zero_smul,add_zero] using (hRead h0).symm
  have hv : (q 0).2 = fderiv ℝ ψ x n := by simpa only [hF₀] using (hVel 0 h0).symm
  have he : (fun r => (q r).2) =ᶠ[𝓝 (0:ℝ)] (fun r => fderiv ℝ ψ (F r) n) :=
    (hU.eventually_mem h0).mono fun r hr => (hVel r hr).symm
  have h₂ := (h₁.congr_of_eventuallyEq he).unique (hq.velocity_jet h0)
  change fderiv ℝ (fderiv ℝ ψ) x n n = (geodesicField G ((q 0).1,(q 0).2)).2 at h₂
  rw [chartGamma_geodesic,hx,hv] at h₂
  unfold immersionA
  rw [h₂,chartGamma_geodesic,sub_self]

/-- The radial physical energy is zero on the entire written room
if it was zero at the central state, including negative radii. -/
theorem horizon_actual_radial_affine_null_all_written_room
    {G : Cov2} {O : Set SpaceTimeModel} {q : ℝ → GeodesicState}
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hQ : TrueGeodesicArc G O q (Icc a b)) (hG : RegularWrittenMetric G O)
    (h0 : chartB G (q 0).1 (q 0).2 (q 0).2 = 0) :
    ∀ t ∈ Icc a b, chartB G (q t).1 (q t).2 (q t).2 = 0 := by
  let E := fun t => chartB G (q t).1 (q t).2 (q t).2
  intro t ht
  by_cases hs : 0 ≤ t
  · exact (horizon_generator_scalar_constant_from_zero_deriv E 0 t hs
      (fun u hu => hQ.energy_jet hG ⟨ha.trans hu.1,hu.2.trans ht.2⟩)).trans h0
  · have ht0 := le_of_not_ge hs
    exact (horizon_generator_scalar_constant_from_zero_deriv E t 0 ht0
      (fun u hu => hQ.energy_jet hG ⟨ht.1.trans hu.1,hu.2.trans hb⟩)).symm.trans h0

end
end EMClassification
#print axioms EMClassification.horizon_actual_tube_radial_geodesic_pays_immersion_affine_slot

#print axioms EMClassification.horizon_actual_radial_affine_null_all_written_room