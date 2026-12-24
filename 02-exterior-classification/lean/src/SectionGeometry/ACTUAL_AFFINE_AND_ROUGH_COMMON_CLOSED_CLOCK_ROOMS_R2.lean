import TOD4_S1_ACTUAL_GLOBAL_ARCLENGTH_LOCAL_TRUE_AFFINE_INVERSE_R2
import TOD6_HORIZON_ACTUAL_CUT_ROUGH_ARC_SAMPLE_AUX_DENSITY_R9

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A genuine physical affine phase with nonzero positive auxiliary
square has one closed affine interval of positive auxiliary density.
All derivatives and interval bounds are read on the same real phase. -/
theorem actualS1_own_affine_arc_has_small_closed_positive_auxiliary_density_room
    (G : Cov2) (O : Set SpaceTimeModel) (I : ℝ→GeodesicState) (J : Set ℝ) (Jo : IsOpen J)
    (A : SpaceTimeModel→ChartBilinear) (AC : ContinuousOn A O)
    (s : ℝ) (S : s∈J) (arc : TrueGeodesicArc G O I J)
    (pos : 0<A (I s).1 (I s).2 (I s).2) :
    ∃ a b m : ℝ,s∈Ioo a b ∧ 0<m ∧ Icc a b⊆J ∧
      ContinuousOn (fun r=>Real.sqrt (A (I r).1 (I r).2 (I r).2)) (Icc a b) ∧
      ∀ r∈Icc a b,m≤Real.sqrt (A (I r).1 (I r).2 (I r).2) := by
  let D := fun r=>Real.sqrt (A (I r).1 (I r).2 (I r).2)
  have Ic : ContinuousOn I J := fun r R=>(arc r R).2.continuousAt.continuousWithinAt
  have Xc := Ic.fst
  have Vc := Ic.snd
  have Dc : ContinuousOn D J :=
    Real.continuous_sqrt.comp_continuousOn
      (((AC.comp Xc (fun r R=>(arc r R).1)).clm_apply Vc).clm_apply Vc)
  have d0 : 0<D s := Real.sqrt_pos.mpr pos
  let m := D s/2
  have m0 : 0<m := half_pos d0
  have mlt : m<D s := half_lt_self d0
  have hDc := (Dc s S).continuousAt (Jo.mem_nhds S)
  have room : {r | r∈J ∧ m<D r}∈𝓝 s := (show ∀ᶠ r in 𝓝 s,r∈J from Jo.mem_nhds S).and (hDc.eventually (lt_mem_nhds mlt))
  obtain ⟨e,e0,E⟩ := Metric.mem_nhds_iff.mp room
  have hB : Icc (s-e/2) (s+e/2)⊆ball s e := by
    intro r R
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [R.1,e0],by linarith only [R.2,e0]⟩
  have U : Icc (s-e/2) (s+e/2)⊆J := fun _ R=>(E (hB R)).1
  exact ⟨s-e/2,s+e/2,m,⟨by linarith only [e0],by linarith only [e0]⟩,
    m0,U,Dc.mono U,fun _ R=>(E (hB R)).2.le⟩

/-- A local Γ-phase relation and almost-everywhere original pace can be
restricted simultaneously to one bona fide interval around the selected
time, while the true affine clock takes values in its closed room. -/
theorem actualS1_same_physical_rough_arc_fits_one_closed_affine_time_room
    (b x : ℝ→SpaceTimeModel) (τ : ℝ→ℝ) (U : Set ℝ) (t a d : ℝ)
    (τC : ContinuousAt τ t) (A : τ t∈Ioo a d)
    (near : ∀ᶠ s in 𝓝 t,s∈U ∧ b s=x (τ s)) :
    ∃ l h,t∈Ioo l h ∧ Icc l h⊆U ∧ MapsTo τ (Icc l h) (Icc a d) ∧
      EqOn b (x∘τ) (Icc l h) := by
  have N : {s | (s∈U ∧ b s=x (τ s)) ∧ τ s∈Ioo a d}∈𝓝 t :=
    near.and (τC.eventually (isOpen_Ioo.mem_nhds A))
  obtain ⟨e,e0,E⟩ := Metric.mem_nhds_iff.mp N
  have hB : Icc (t-e/2) (t+e/2)⊆ball t e := by
    intro r R
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [R.1,e0],by linarith only [R.2,e0]⟩
  refine ⟨t-e/2,t+e/2,⟨by linarith only [e0],by linarith only [e0]⟩,?_⟩
  exact ⟨fun _ R=>(E (hB R)).1.1,fun _ R=>Ioo_subset_Icc_self (E (hB R)).2,
    fun _ R=>(E (hB R)).1.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_own_affine_arc_has_small_closed_positive_auxiliary_density_room
#print axioms EMClassification.Tod4.actualS1_same_physical_rough_arc_fits_one_closed_affine_time_room
