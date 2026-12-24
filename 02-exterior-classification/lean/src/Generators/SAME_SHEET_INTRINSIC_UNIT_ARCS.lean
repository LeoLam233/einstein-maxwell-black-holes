import TOD6_HORIZON_GENERATOR_SAME_SHEET_SPRAY_SCALE_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
open GeodesicPath

/-- Every sufficiently small true tangent initial state has its
unit-time intrinsic arc inside the same original graph patch. -/
theorem horizon_original_intrinsic_spray_small_unit_arc
    (G : Cov2) (b : SpaceModel → ℝ) (U : Set SpaceModel)
    (hU : IsOpen U) {x : SpaceModel} (hx : x ∈ U)
    (hV : ∀ q : SpaceModel × SpaceModel, q.1 ∈ U →
      ContDiffAt ℝ ∞ (horizonActualProjectedGraphSpray G b) q) :
    ∃ O : Set (SpaceModel × SpaceModel), IsOpen O ∧ (x,0) ∈ O ∧
      ∀ q ∈ O, ∃ c : ℝ → SpaceModel × SpaceModel,
        c 0 = q ∧ ∀ t ∈ Icc (0:ℝ) 1, (c t).1 ∈ U ∧
          HasDerivAt c (horizonActualProjectedGraphSpray G b (c t)) t := by
  let Z := (Prod.fst : SpaceModel × SpaceModel → SpaceModel) ⁻¹' U
  have hZo : IsOpen Z := hU.preimage continuous_fst
  have hVz : ContDiffOn ℝ ∞ (horizonActualProjectedGraphSpray G b) Z :=
    fun q hq => (hV q hq).contDiffWithinAt
  obtain ⟨T,hT,W,hWo,hW₀,_,_,_,hA⟩ := generator_actual_smooth_ode_on_open_equilibrium
    (horizonActualProjectedGraphSpray G b) hZo hVz
    (show (x,0) ∈ Z from hx) (horizon_actual_projected_graph_spray_rest G b x)
  let O := horizonIntrinsicStateScale T⁻¹ ⁻¹' W
  refine ⟨O,hWo.preimage (horizonIntrinsicStateScale T⁻¹).continuous,?_,?_⟩
  · change horizonIntrinsicStateScale T⁻¹ (x,0) ∈ W
    simpa only [horizon_intrinsic_state_scale_apply,smul_zero] using hW₀
  · intro q hq
    obtain ⟨f,hf,_,hfD⟩ := hA (horizonIntrinsicStateScale T⁻¹ q) hq
    let c := fun t => horizonIntrinsicStateScale T (f (T*t))
    refine ⟨c,?_,?_⟩
    · change horizonIntrinsicStateScale T (f (T*0)) = q
      rw [mul_zero,hf]
      rcases q with ⟨z,v⟩
      simp only [horizon_intrinsic_state_scale_apply,smul_inv_smul₀ hT.ne']
    · intro t ht
      have hm : T*t ∈ Icc (-T) T := by
        exact ⟨(neg_nonpos.mpr hT.le).trans (mul_nonneg hT.le ht.1),
          by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hT.le⟩
      exact ⟨(hfD _ hm).1,horizon_original_intrinsic_spray_rescaled_arc G b f T t (hfD _ hm).2⟩

end
end EMClassification
#print axioms EMClassification.horizon_original_intrinsic_spray_small_unit_arc