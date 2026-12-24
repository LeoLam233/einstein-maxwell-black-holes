import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_WRITTEN_INVERSE_ATLAS_R3
import TOD6_HORIZON_ACTUAL_CUT_SPACELIKE_CHART_VARIATION_R5

/-! The local original cut can be straightened along a strict
timelike direction, even where the original Killing field is
spacelike. The actual spacelike differential rules out a linear
dependence of the new physical time column. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section

theorem actualS1_auxiliary_transverse_time_column_has_injective_same_cut_jet
    (J : SpaceModel→L[ℝ] SpaceTimeModel) (v : SpaceTimeModel)
    (Jinj : Injective J) (vX : v∉LinearMap.range J.toLinearMap)
    (L : (ℝ×SpaceModel)→L[ℝ] SpaceTimeModel)
    (read : ∀ p,L p=p.1 • v+J p.2) :
    Injective L := by
  have ker (p : ℝ×SpaceModel) (P : L p=0) : p=0 := by
    by_cases T : p.1=0
    · have Q : J p.2=0 := by simpa only [read,T,zero_smul,zero_add] using P
      exact Prod.ext T (Jinj (show J p.2=J (0:SpaceModel) from Q.trans (J.map_zero).symm))
    · exfalso
      apply vX
      refine ⟨(-p.1⁻¹) • p.2,?_⟩
      have Q : J p.2+p.1 • v=0 := by simpa only [add_comm] using (read p ▸ P)
      have E : J p.2= -(p.1 • v) := by
        calc
          _ = (J p.2+p.1 • v)-p.1 • v := by abel
          _ = _ := by rw [Q,zero_sub]
      change J ((-p.1⁻¹) • p.2)=v
      rw [map_smul,E,smul_neg,smul_smul,neg_mul,inv_mul_cancel₀ T,neg_smul,one_smul,neg_neg]
  intro p q E
  have Z : L (p-q)=0 := by rw [map_sub,E,sub_self]
  exact sub_eq_zero.mp (ker _ Z)

theorem actualS1_true_cut_with_timelike_auxiliary_column_has_smooth_written_box
    (f : SpaceModel→SpaceTimeModel) (z : SpaceModel) (F : ContDiffAt ℝ ∞ f z)
    (J : SpaceModel→L[ℝ] SpaceTimeModel) (Df : HasFDerivAt f J z)
    (v : SpaceTimeModel) (Jinj : Injective J) (vX : v∉LinearMap.range J.toLinearMap) :
    ∃ e : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel,
      (0,z)∈e.source ∧ EqOn e (fun p=>p.1 • v+f p.2) e.source ∧
      ∀ᶠ y in 𝓝 z,(0,y)∈e.source ∧ e (0,y)=f y := by
  let P := fun p : ℝ×SpaceModel=>p.1 • v+f p.2
  let L₀ := (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  let L₁ : ℝ→L[ℝ] SpaceTimeModel := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let L : (ℝ×SpaceModel)→L[ℝ] SpaceTimeModel :=
    L₁.comp (ContinuousLinearMap.fst ℝ ℝ SpaceModel)+J.comp L₀
  have dP : HasFDerivAt P L (0,z) := by
    have p₁ : HasFDerivAt (fun p : ℝ×SpaceModel=>p.1 • v)
        (L₁.comp (ContinuousLinearMap.fst ℝ ℝ SpaceModel)) (0,z) :=
      L₁.hasFDerivAt.comp (0,z) (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt
    have p₂ : HasFDerivAt (fun p : ℝ×SpaceModel=>f p.2) (J.comp L₀) (0,z) :=
      Df.comp (0,z) L₀.hasFDerivAt
    exact p₁.add p₂
  have sP : ContDiffAt ℝ ∞ P (0,z) :=
    (contDiff_fst.smul contDiff_const).contDiffAt.add (F.comp (0,z) contDiff_snd.contDiffAt)
  have inj := actualS1_auxiliary_transverse_time_column_has_injective_same_cut_jet J v Jinj vX L
    (fun _=>rfl)
  have dim : Module.finrank ℝ (ℝ×SpaceModel)=Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  have sur : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) dim).mp inj
  let D : (ℝ×SpaceModel)≃L[ℝ] SpaceTimeModel :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have dIso : HasFDerivAt P D.toContinuousLinearMap (0,z) := dP
  let e := sP.toOpenPartialHomeomorph P dIso (by decide)
  have E : ((0,z):ℝ×SpaceModel)∈e.source := sP.mem_toOpenPartialHomeomorph_source dIso (by decide)
  refine ⟨e,E,fun _ _=>rfl,?_⟩
  have Z : ContinuousAt (fun y : SpaceModel=>((0:ℝ),y)) z :=
    continuous_const.continuousAt.prodMk continuous_id.continuousAt
  filter_upwards [Z.tendsto.eventually (e.open_source.eventually_mem E)] with y Y
  refine ⟨Y,?_⟩
  change (0:ℝ) • v+f y=f y
  rw [zero_smul,zero_add]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_auxiliary_transverse_time_column_has_injective_same_cut_jet
#print axioms EMClassification.Tod4.actualS1_true_cut_with_timelike_auxiliary_column_has_smooth_written_box
