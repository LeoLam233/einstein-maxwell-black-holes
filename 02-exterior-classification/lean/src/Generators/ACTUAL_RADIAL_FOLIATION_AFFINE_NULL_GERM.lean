import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_PAYS_AFFINE_SLOT_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The actual radial affine geodesics and their null tangent supply
both the pulled-back affine slot and the zero germ on the full
original parameter box. The germ is not merely zero along one line. -/
theorem horizon_tube_radial_foliation_pays_affine_and_null_germ
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (G : Cov2) (ψ : Q → SpaceTimeModel) (N : Q)
    (D : Set Q) (hD : IsOpen D) (O : Set SpaceTimeModel)
    (hΨ : ContDiffOn ℝ (1+1) ψ D)
    (hR : ∀ x ∈ D, ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧
      ∃ q : ℝ → GeodesicState, TrueGeodesicArc G O q U ∧
      MapsTo (fun t : ℝ => x+t • N) U D ∧
      EqOn (fun t : ℝ => ψ (x+t • N)) (fun t => (q t).1) U ∧
      chartB G (q 0).1 (q 0).2 (q 0).2 = 0) :
    (∀ x ∈ D, immersionA G ψ x N = 0) ∧
      (∀ x ∈ D, (fun y => immersionMetric G ψ y N N) =ᶠ[𝓝 x] 0) := by
  constructor
  · intro x hx
    obtain ⟨U,hU,h0,q,hq,hMap,hRead,_⟩ := hR x hx
    exact horizon_actual_tube_radial_geodesic_pays_immersion_affine_slot G ψ x N q U hU
      h0 hq (hΨ.contDiffAt (hD.mem_nhds hx)) hRead
      (fun r hr => (hΨ.contDiffAt (hD.mem_nhds (hMap hr))).differentiableAt (by norm_num))
  · intro x hx
    filter_upwards [hD.eventually_mem hx] with y hy
    obtain ⟨U,hU,h0,q,hq,_,hRead,hNull⟩ := hR y hy
    have hLine : HasDerivAt (fun t : ℝ => y+t • N) N 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const N).const_add y
    have hd := (hΨ.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num)
    have hJet := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine
      (by simp only [zero_smul,add_zero])
    have hEq : (fun t => (q t).1) =ᶠ[𝓝 (0:ℝ)] ψ ∘ (fun t : ℝ => y+t • N) :=
      (hU.eventually_mem h0).mono (fun t ht => (hRead ht).symm)
    have hVel := (hJet.congr_of_eventuallyEq hEq).unique (hq.position_jet h0)
    have hBase : ψ y = (q 0).1 := by simpa only [zero_smul,add_zero] using hRead h0
    change immersionMetric G ψ y N N = 0
    unfold immersionMetric
    rwa [hBase,hVel]

end
end EMClassification
#print axioms EMClassification.horizon_tube_radial_foliation_pays_affine_and_null_germ