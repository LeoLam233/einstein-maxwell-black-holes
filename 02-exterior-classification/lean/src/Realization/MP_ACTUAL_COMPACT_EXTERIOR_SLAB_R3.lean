import TOD2_REALIZATION_MP_ACTUAL_FINITE_CLOCK_SLAB

namespace EMClassification
open Set Filter Function Metric
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_MP_actual_radius_is_continuous (c:Spatial) :
    Continuous (mpActualAmbientRadius c) := by
  unfold mpActualAmbientRadius spatialDot
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _=>
    ((continuous_apply i).sub continuous_const).mul ((continuous_apply i).sub continuous_const)))

/-- The compact set depends only on the true initial point and the
physical time cap. It is independent of the incoming curve. -/
def normMPActualExteriorSlabCore {k:ℕ} (P:MPCenters k) (y:Spatial) (B:ℝ) : Set Spatial :=
  closedBall y B ∩ ⋂ i:Fin k,{x:Spatial|
    (((mpActualAmbientRadius (P.center i) y)⁻¹+(1/(P.mass i)^2)*B)⁻¹)≤
      mpActualAmbientRadius (P.center i) x}

theorem norm_MP_actual_exterior_slab_core_compact {k:ℕ} (P:MPCenters k)
    (y:Spatial) (B:ℝ) : IsCompact (normMPActualExteriorSlabCore P y B) := by
  unfold normMPActualExteriorSlabCore
  exact (isCompact_closedBall y B).inter_right
    (isClosed_iInter fun i=>isClosed_le continuous_const (norm_MP_actual_radius_is_continuous (P.center i)))

theorem norm_MP_actual_exterior_slab_core_contains_no_puncture
    {k:ℕ} (P:MPCenters k) (y:Spatial) (B:ℝ) (B0:0≤B)
    (Y:∀i:Fin k,y≠P.center i) (x:Spatial) (X:x∈normMPActualExteriorSlabCore P y B) :
    ∀ i:Fin k,x≠P.center i := by
  intro i xi
  have r0 := (norm_MP_actual_ambient_radius_smooth_away (P.center i) y (Y i)).2
  have h₀ : 0<(mpActualAmbientRadius (P.center i) y)⁻¹+(1/(P.mass i)^2)*B :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr r0) (by positivity)
  have H := mem_iInter.mp X.2 i
  have h : mpActualAmbientRadius (P.center i) x=0 := by
    rw [xi]
    simp [mpActualAmbientRadius,spatialDot]
  change (((mpActualAmbientRadius (P.center i) y)⁻¹+(1/(P.mass i)^2)*B)⁻¹)≤
    mpActualAmbientRadius (P.center i) x at H
  rw [h] at H
  exact (inv_pos.mpr h₀).not_ge H

theorem norm_MP_actual_causal_arc_remains_in_fixed_compact_exterior_slab
    {k:ℕ} (P:MPCenters k) (γ v:ℝ→Spatial) (T t:ℝ→ℝ) (a b:ℝ)
    (G:ContinuousOn γ (Icc a b)) (S:ContinuousOn T (Icc a b))
    (GD:∀x∈Ioo a b,HasDerivAt γ (v x) x) (TD:∀x∈Ioo a b,HasDerivAt T (t x) x)
    (X:∀x∈Icc a b,∀i:Fin k,γ x≠P.center i)
    (C:∀x,∀hx:x∈Ioo a b,
      P.metric (T x,⟨γ x,X x ⟨hx.1.le,hx.2.le⟩⟩) (t x,v x) (t x,v x)≤0)
    (F:∀x,∀hx:x∈Ioo a b,
      P.metric (T x,⟨γ x,X x ⟨hx.1.le,hx.2.le⟩⟩) (t x,v x) (1,0)<0)
    (aB:a≤b) :
    let K:=normMPActualExteriorSlabCore P (γ a) (T b-T a)
    IsCompact K ∧ (∀x∈K,∀ i:Fin k,x≠P.center i) ∧ MapsTo γ (Icc a b) K := by
  intro K
  obtain ⟨B,H⟩ := norm_MP_original_clock_slab_away_from_every_center P γ v T t a b G S GD TD X C F aB
  refine ⟨norm_MP_actual_exterior_slab_core_compact P _ _,
    fun x X₀=>norm_MP_actual_exterior_slab_core_contains_no_puncture P _ _ B (X a ⟨le_rfl,aB⟩) x X₀,?_⟩
  intro x Xx
  have h := H x Xx
  exact ⟨by simpa only [mem_closedBall,dist_eq_norm] using h.1,mem_iInter.mpr h.2⟩

end
end EMClassification
#print axioms EMClassification.norm_MP_actual_exterior_slab_core_compact
#print axioms EMClassification.norm_MP_actual_exterior_slab_core_contains_no_puncture
#print axioms EMClassification.norm_MP_actual_causal_arc_remains_in_fixed_compact_exterior_slab
