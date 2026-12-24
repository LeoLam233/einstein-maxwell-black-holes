import TOD4_TOD5_S1_ACTUAL_FINITE_LABEL_PARTITION_GLUES_ONE_NATIVE_INWARD_FIELD_GERM_R2

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inward column chosen at a true retained point works
uniformly throughout a small physical launch room. Its
inactive constraints are still strictly positive there; each
active constraint has a uniformly positive differential
on that same fixed original chart column. -/
theorem actualS1_same_fixed_native_column_stays_uniformly_inward_for_every_incident_face
    {I : Type*} [Finite I] (d : I→E→ℝ) (z v : E)
    (D : ∀ i,ContDiffAt ℝ 1 (d i) z) (pos : ∀ i,0≤d i z)
    (inward : ∀ i,d i z=0→0<fderiv ℝ (d i) z v) :
    ∃ ε>0,∃ O : Set E,IsOpen O ∧ z∈O ∧
      ∀ x∈O,∀ i,ContDiffAt ℝ 1 (d i) x ∧
        ((ε≤d i x) ∨ (ε≤fderiv ℝ (d i) x v)) := by
  classical
  let ρ (i : I) := if d i z=0 then fderiv ℝ (d i) z v else d i z
  have ρ0 (i : I) : 0<ρ i := by
    by_cases Z : d i z=0
    · simpa only [ρ,ite_eq_left Z] using inward i Z
    · have P : 0<d i z := lt_of_le_of_ne (pos i) (Ne.symm Z)
      simpa only [ρ,ite_eq_right Z] using P
  obtain ⟨ε,ε0,E⟩ : ∃ ε : ℝ,0<ε ∧ ∀ i,ε<ρ i := by
    have M : ∀ᶠ e in 𝓝 (0:ℝ),∀ i,e<ρ i :=
      Filter.eventually_all.mpr (fun i=>Iio_mem_nhds (ρ0 i))
    have N : ∀ᶠ e in 𝓝[>] (0:ℝ),∀ i,e<ρ i := M.filter_mono nhdsWithin_le_nhds
    have P : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
    obtain ⟨e,Q,H⟩ := (P.and N).exists
    exact ⟨e,Q,H⟩
  have H : ∀ᶠ x in 𝓝 z,∀ i,ContDiffAt ℝ 1 (d i) x ∧
      ((ε≤d i x) ∨ (ε≤fderiv ℝ (d i) x v)) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases Q : d i z=0
    · have Fc : ContinuousAt (fun x=>fderiv ℝ (d i) x v) z :=
        (((D i).fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt
      have P : ε<fderiv ℝ (d i) z v := by simpa only [ρ,ite_eq_left Q] using E i
      filter_upwards [(D i).eventually (by decide),Fc.tendsto.eventually (Ioi_mem_nhds P)] with x S P
      exact ⟨S,Or.inr P.le⟩
    · have P : ε<d i z := by simpa only [ρ,ite_eq_right Q] using E i
      filter_upwards [(D i).eventually (by decide),(D i).continuousAt.tendsto.eventually (Ioi_mem_nhds P)] with x S P
      exact ⟨S,Or.inl P.le⟩
  obtain ⟨O,R,Oo,Oz⟩ := _root_.mem_nhds_iff.mp H
  exact ⟨ε,ε0,O,Oo,Oz,R⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_fixed_native_column_stays_uniformly_inward_for_every_incident_face
