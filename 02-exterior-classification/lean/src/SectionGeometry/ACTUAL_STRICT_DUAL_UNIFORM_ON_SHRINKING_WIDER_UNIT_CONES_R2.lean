import TOD4_S1_ACTUAL_TEMPORAL_COMPACT_FUTURE_WIDER_PHASE_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A physical strict conormal at q remains uniformly positive on
a genuinely wider nearby unit cone. Both the metric relaxation and
the strictly positive margin are paid by the same compact bad-set
argument. This is the local test needed on shrinking wider arcs. -/
theorem actualS1_original_strict_conormal_uniform_on_wider_unit_cones
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (O : Set SpaceTimeModel) (Oo : IsOpen O) (q : SpaceTimeModel) (qO : q∈O)
    (C : ChartCone G O V) (GC : ContinuousOn (chartB G) O)
    (L : SpaceTimeModel→SpaceTimeModel→L[ℝ]ℝ) (LC : ContinuousOn L O)
    (pos : ∀ u,ChartCausal G V q u→0<L q u) :
    ∃ ε>0,∀ x∈ball q ε,x∈O ∧ ∀ u,‖u‖=1→
      chartB G x u u≤ε→chartB G x u (V x)≤0→ε<L x u := by
  let X := SpaceTimeModel×(ℝ×ℝ)
  let a : X := (q,0,0)
  obtain ⟨r,r0,R⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Oo.mem_nhds qO)
  let K := closedBall a r
  let S := sphere (0:SpaceTimeModel) 1
  let W := K×ˢS
  have Wc : IsCompact W := IsCompact.prod (isCompact_closedBall _ _) (isCompact_sphere _ _)
  let P : X×SpaceTimeModel→SpaceTimeModel := fun z=>z.1.1
  let F : X×SpaceTimeModel→ℝ := fun z=>chartB G (P z) z.2 z.2-z.1.2.1
  let J : X×SpaceTimeModel→ℝ := fun z=>chartB G (P z) z.2 (V (P z))
  let H : X×SpaceTimeModel→ℝ := fun z=>L (P z) z.2-z.1.2.2
  have PC : Continuous P := continuous_fst.comp continuous_fst
  have PO : MapsTo P W O := by
    intro z Z
    apply R
    rw [mem_closedBall]
    have E : dist z.1 a≤r := Z.1
    rw [Prod.dist_eq] at E
    exact (le_max_left _ _).trans E
  have EC : ContinuousOn (fun z : X×SpaceTimeModel=>z.1.2.1) W :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn
  have DC : ContinuousOn (fun z : X×SpaceTimeModel=>z.1.2.2) W :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn
  have GC' := ((GC.comp PC.continuousOn PO).clm_apply continuous_snd.continuousOn)
  have FC : ContinuousOn F W := (GC'.clm_apply continuous_snd.continuousOn).sub EC
  have JC : ContinuousOn J W := GC'.clm_apply (C.continuous.comp PC.continuousOn PO)
  have HC : ContinuousOn H W := ((LC.comp PC.continuousOn PO).clm_apply continuous_snd.continuousOn).sub DC
  let Bad := {z : W | F z.val≤0 ∧ J z.val≤0 ∧ H z.val≤0}
  let _ : CompactSpace W := isCompact_iff_compactSpace.mp Wc
  have Bc : IsCompact Bad := ((isClosed_le (continuousOn_iff_continuous_domRestrict.mp FC) continuous_const).inter
    ((isClosed_le (continuousOn_iff_continuous_domRestrict.mp JC) continuous_const).inter
      (isClosed_le (continuousOn_iff_continuous_domRestrict.mp HC) continuous_const))).isCompact
  let E := (fun z : W=>z.val.1) '' Bad
  have Ec : IsClosed E := (Bc.image (continuous_fst.comp continuous_subtype_val)).isClosed
  have aE : a∉E := by
    rintro ⟨⟨⟨x,u⟩,Z⟩,B,M⟩
    have M' : x=a := M
    subst x
    have E₀ : chartB G q u u≤0 := by simpa only [F,P,a,sub_zero] using B.1
    have E₁ : chartB G q u (V q)≤0 := B.2.1
    have E₂ : L q u≤0 := by simpa only [H,P,a,sub_zero] using B.2.2
    have N : u≠0 := by
      have P : ‖u‖=1 := by simpa only [S,mem_sphere,dist_zero_right] using Z.2
      intro A
      rw [A,norm_zero] at P
      exact zero_ne_one P
    have U : ChartCausal G V q u :=
      ⟨E₀,lt_of_le_of_ne E₁ (C.pair_ne_zero qO N E₀ (C.time q qO))⟩
    exact (not_lt_of_ge E₂) (pos u U)
  have ne : K∩Eᶜ∈𝓝 a :=
    inter_mem (closedBall_mem_nhds _ r0) (Ec.isOpen_compl.mem_nhds aE)
  obtain ⟨b,b0,B⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ne
  let ε := b/2
  have ε0 : 0<ε := by dsimp only [ε]; positivity
  refine ⟨ε,ε0,fun x Xb=>?_⟩
  let z : X := (x,ε,ε)
  have Z : z∈closedBall a b := by
    rw [mem_closedBall,show dist z a=max (dist x q) ε by
      dsimp only [z,a]; rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ε0,max_self]]
    rw [max_le_iff]
    exact ⟨(mem_ball.mp Xb).le.trans (by dsimp only [ε]; linarith only [b0]),by dsimp only [ε]; linarith only [b0]⟩
  have good := B Z
  have xO : x∈O := by
    apply R
    rw [mem_closedBall]
    have T : dist z a≤r := good.1
    rw [Prod.dist_eq] at T
    exact (le_max_left _ _).trans T
  refine ⟨xO,?_⟩
  intro u U U0 U1
  by_contra! H'
  have US : u∈S := by simpa only [S,mem_sphere,dist_zero_right] using U
  let w : W := ⟨(z,u),good.1,US⟩
  have HH : w∈Bad := ⟨sub_nonpos.mpr U0,U1,sub_nonpos.mpr H'⟩
  exact good.2 ⟨w,HH,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_strict_conormal_uniform_on_wider_unit_cones