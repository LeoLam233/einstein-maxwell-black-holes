import TOD6_HORIZON_ACTUAL_AFFINE_AUX_DENSITY_CLIP_CLOCK
import TOD4_S1_ACTUAL_TEMPORAL_WIDENED_OBSERVER_CONES_R4

open Set Filter Function Metric MeasureTheory
open scoped Topology Interval
namespace EMClassification.Tod4
noncomputable section

/-- Every same actual regular finite arc can be parameterized by its
genuine auxiliary length, with the original interval endpoints and
orientation. A widening remains unchanged under this positive rescale. -/
theorem actualS1_original_regular_finite_arc_uses_own_positive_auxiliary_clock
    (A : SpaceTimeModel→ChartBilinear) (x v : ℝ→SpaceTimeModel)
    (a b : ℝ) (ab : a≤b)
    (D : ∀ t∈Icc a b,HasDerivAt x (v t) t)
    (DC : ContinuousOn (fun t=>Real.sqrt (A (x t) (v t) (v t))) (Icc a b))
    (AP : ∀ t∈Icc a b,0<A (x t) (v t) (v t)) :
    let ρ := fun t=>Real.sqrt (A (x t) (v t) (v t))
    let L := ∫ t in a..b,ρ t
    ∃ τ : ℝ→ℝ,Continuous τ ∧ StrictMono τ ∧ 0≤L ∧ τ 0=a ∧ τ L=b ∧
      MapsTo τ (Icc 0 L) (Icc a b) ∧
      ∀ s∈Icc 0 L,
        let w := (ρ (τ s))⁻¹ • v (τ s)
        (0<(ρ (τ s))⁻¹) ∧ HasDerivAt (x∘τ) w s ∧ A (x (τ s)) w w=1 := by
  intro ρ L
  have hc : (Icc a b).Nonempty := ⟨a,left_mem_Icc.mpr ab⟩
  obtain ⟨t,T,hT⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_isMinOn hc DC
  let m := ρ t
  have m0 : 0<m := Real.sqrt_pos.mpr (AP t T)
  have low (s : ℝ) (S : s∈Icc a b) : m≤ρ s := hT S
  obtain ⟨F,E,EC,FD,Em,Eq⟩ := horizon_actual_affine_aux_density_clip_clock ρ a b m ab DC low
  obtain ⟨ψ,ψC,R,J,Dψ⟩ := horizon_uniform_positive_clock_inverse F E m m0 FD Em
  have FM : StrictMono F := by
    intro s t st
    exact sub_pos.mp ((mul_pos m0 (sub_pos.mpr st)).trans_le
      (horizon_uniform_positive_clock_secant F E m FD Em st.le))
  have span : F b-F a=L := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>FD s) (EC.intervalIntegrable a b)
    rw [←H]
    apply intervalIntegral.integral_congr
    intro s S
    exact Eq (by simpa only [uIcc_of_le ab] using S)
  let τ := fun s=>ψ (s+F a)
  have n0 : 0≤L := by rw [←span]; exact sub_nonneg.mpr (FM.monotone ab)
  have Q₀ : τ 0=a := by simp only [τ,zero_add,J]
  have Q₁ : τ L=b := by
    change ψ (L+F a)=b
    rw [←span,sub_add_cancel,J]
  have TM : StrictMono τ := by
    intro s t st
    apply FM.lt_iff_lt.mp
    change F (ψ (s+F a))<F (ψ (t+F a))
    rw [R,R]
    linarith only [st]
  refine ⟨τ,ψC.comp (continuous_id.add continuous_const),TM,n0,Q₀,Q₁,?_,?_⟩
  · intro s S
    exact ⟨Q₀ ▸ TM.monotone S.1,Q₁ ▸ TM.monotone S.2⟩
  · intro s S
    have ts : τ s∈Icc a b := ⟨Q₀ ▸ TM.monotone S.1,Q₁ ▸ TM.monotone S.2⟩
    have d : HasDerivAt τ ((ρ (τ s))⁻¹) s := by
      have D₀ : HasDerivAt (fun s=>s+F a) 1 s := by
        simpa only [id_eq] using (hasDerivAt_id s).add_const (F a)
      have Q := (Dψ (s+F a)).scomp s D₀
      change HasDerivAt τ (1 • (E (τ s))⁻¹) s at Q
      simpa only [one_smul,Eq ts] using Q
    have r0 : 0<ρ (τ s) := Real.sqrt_pos.mpr (AP _ ts)
    refine ⟨inv_pos.mpr r0,(D _ ts).scomp s d,?_⟩
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    have H : (ρ (τ s))^2=A (x (τ s)) (v (τ s)) (v (τ s)) := Real.sq_sqrt (AP _ ts).le
    rw [←H]
    field_simp [r0.ne']

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_regular_finite_arc_uses_own_positive_auxiliary_clock
