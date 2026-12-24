import TOD4_S1_ACTUAL_TEMPORAL_COMPACT_FUTURE_WIDER_PHASE_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A defining differential strictly positive at an actual cut
point remains strictly positive on the actual future cones near
the point. Closed bad unit directions have compact projection.
The observer excludes the zero future-pairing boundary. -/
theorem actualS1_original_conormal_stays_positive_on_nearby_true_future_directions
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (O : Set SpaceTimeModel) (Oo : IsOpen O) (q : SpaceTimeModel) (qO : q∈O)
    (C : ChartCone G O V) (GC : ContinuousOn (chartB G) O)
    (L : SpaceTimeModel→SpaceTimeModel→L[ℝ]ℝ) (LC : ContinuousOn L O)
    (pos : ∀ u,ChartCausal G V q u→0<L q u) :
    ∀ᶠ x in 𝓝 q,x∈O ∧ ∀ u,ChartCausal G V x u→0<L x u := by
  obtain ⟨r,r0,R⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Oo.mem_nhds qO)
  let K := closedBall q r
  let S := sphere (0:SpaceTimeModel) 1
  let W := K×ˢS
  have Wc : IsCompact W := IsCompact.prod (isCompact_closedBall _ _) (isCompact_sphere _ _)
  let F : GeodesicState→ℝ := fun z=>chartB G z.1 z.2 z.2
  let J : GeodesicState→ℝ := fun z=>chartB G z.1 z.2 (V z.1)
  let H : GeodesicState→ℝ := fun z=>L z.1 z.2
  have zO : MapsTo Prod.fst W O := fun _ Z=>R Z.1
  have FC : ContinuousOn F W :=
    (((GC.comp continuous_fst.continuousOn zO).clm_apply continuous_snd.continuousOn).clm_apply
      continuous_snd.continuousOn)
  have JC : ContinuousOn J W :=
    (((GC.comp continuous_fst.continuousOn zO).clm_apply continuous_snd.continuousOn).clm_apply
      (C.continuous.comp continuous_fst.continuousOn zO))
  have HC : ContinuousOn H W := (LC.comp continuous_fst.continuousOn zO).clm_apply continuous_snd.continuousOn
  let B := {z : W | F z.val≤0 ∧ J z.val≤0 ∧ H z.val≤0}
  let _ : CompactSpace W := isCompact_iff_compactSpace.mp Wc
  have Bc : IsCompact B := by
    exact ((isClosed_le (continuousOn_iff_continuous_domRestrict.mp FC) continuous_const).inter
      ((isClosed_le (continuousOn_iff_continuous_domRestrict.mp JC) continuous_const).inter
        (isClosed_le (continuousOn_iff_continuous_domRestrict.mp HC) continuous_const))).isCompact
  let E := (fun z : W=>z.val.1) '' B
  have Ec : IsClosed E := (Bc.image (continuous_fst.comp continuous_subtype_val)).isClosed
  have qE : q∉E := by
    rintro ⟨⟨⟨x,u⟩,Jw⟩,Z,E'⟩
    have e : x=q := E'
    have N : u≠0 := by
      have P : ‖u‖=1 := by simpa only [S,mem_sphere,dist_zero_right] using Jw.2
      intro A
      rw [A,norm_zero] at P
      exact zero_ne_one P
    have X : x∈O := R Jw.1
    have P : chartB G x u (V x)<0 :=
      lt_of_le_of_ne Z.2.1 (C.pair_ne_zero X N Z.1 (C.time x X))
    have A : ChartCausal G V x u := ⟨Z.1,P⟩
    have H' : L x u≤0 := Z.2.2
    rw [e] at A H'
    exact H'.not_gt (pos u A)
  have Knear : ∀ᶠ x in 𝓝 q,x∈K := closedBall_mem_nhds q r0
  filter_upwards [Ec.isOpen_compl.eventually_mem qE,Knear] with x xE XK
  refine ⟨R XK,?_⟩
  intro u U
  have U0 : u≠0 := by
    intro Z
    have J' := U.2
    rw [Z,map_zero,zero_apply] at J'
    exact (lt_irrefl (0:ℝ)) J'
  let a := ‖u‖⁻¹
  have a0 : 0<a := inv_pos.mpr (norm_pos_iff.mpr U0)
  let w := a • u
  have WS : w∈S := by
    change dist (a • u) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos a0]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr U0).ne'
  by_contra! N
  let z : W := ⟨(x,w),XK,WS⟩
  have ZF : F z.val≤0 := by
    change chartB G x (a • u) (a • u)≤0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos a0.le (mul_nonpos_of_nonneg_of_nonpos a0.le U.1)
  have ZJ : J z.val≤0 := by
    change chartB G x (a • u) (V x)≤0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos a0.le U.2.le
  have ZH : H z.val≤0 := by
    change L x (a • u)≤0
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos a0.le N
  exact xE ⟨z,⟨ZF,ZJ,ZH⟩,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_conormal_stays_positive_on_nearby_true_future_directions