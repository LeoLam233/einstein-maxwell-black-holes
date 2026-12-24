import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import NULL_AREA_ACTUAL_WEIGHTED_DIVERGENCE_R3
import NULL_AREA_REGULAR_PHYSICAL_COVECTOR_R2

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_graph_horizontal_differential_read
    (b : SpaceModel → ℝ) {x : SpaceModel} (hb : DifferentiableAt ℝ b x) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    ∀ i : Fin 3, fderiv ℝ X x (nullAreaWrittenAxis i) =
      eAxis i.succ + (fderiv ℝ b x (nullAreaWrittenAxis i)) • eAxis 0 := by
  dsimp only
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y : SpaceModel => J (b y,y)
  have hX : HasFDerivAt X (J.toContinuousLinearMap.comp
      ((fderiv ℝ b x).prod (ContinuousLinearMap.id ℝ SpaceModel))) x :=
    J.hasFDerivAt.comp x (hb.hasFDerivAt.prodMk (hasFDerivAt_id x))
  intro i
  change fderiv ℝ X x (nullAreaWrittenAxis i) = _
  rw [hX.fderiv]
  change J (fderiv ℝ b x (nullAreaWrittenAxis i),nullAreaWrittenAxis i) = _
  have hsp : J (0,nullAreaWrittenAxis i) = eAxis i.succ := by
    rw [← nullAreaSpaceTime_vertical_base (eAxis i.succ),horizon_graphProjection_axes.2]
    simp [eAxis,Fin.succ_ne_zero,Ne.symm,J]
  rw [← hsp,← nullAreaSpaceTime_vertical_one,← J.map_smul,← J.map_add]
  apply congrArg J
  ext <;> simp

/-- The weighted ambient divergence minus the derivative of the
same graph's tangential current is the single vertical derivative of
the physical conormal current. This is a direct chain-rule identity. -/
theorem horizon_graph_weighted_divergence_transverse
    (_G : Cov2) (b : SpaceModel → ℝ) (ρ : SpaceTimeModel → ℝ)
    (k : SpaceTimeModel → SpaceTimeModel) {x : SpaceModel} (hb : DifferentiableAt ℝ b x) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let y₀ := X x
    let r := horizonActualGraphDefining b
    let Z := fun y => ρ y • k y
    DifferentiableAt ℝ Z y₀ →
    chartWeightedDivergence ρ k y₀ -
      (∑ i : Fin 3, fderiv ℝ (fun y => ρ (X y)*k (X y) i.succ) x (nullAreaWrittenAxis i)) =
    fderiv ℝ r y₀ (fderiv ℝ Z y₀ (eAxis 0)) := by
  dsimp only
  intro hZ
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y : SpaceModel => J (b y,y)
  let y₀ := X x
  let r := horizonActualGraphDefining b
  let Z := fun y => ρ y • k y
  have hXd : DifferentiableAt ℝ X x :=
    J.differentiableAt.comp x (hb.prodMk differentiableAt_id)
  have hZc (i : Ix4) : HasFDerivAt (fun y => ρ y*k y i)
      ((axisRead i).comp (fderiv ℝ Z y₀)) y₀ := by
    change HasFDerivAt ((axisRead i) ∘ Z) _ _
    exact (axisRead i).hasFDerivAt.comp y₀ hZ.hasFDerivAt
  have hZA (i : Fin 3) :
      fderiv ℝ (fun y => ρ (X y)*k (X y) i.succ) x (nullAreaWrittenAxis i) =
        fderiv ℝ Z y₀ (eAxis i.succ) i.succ +
          fderiv ℝ b x (nullAreaWrittenAxis i) * fderiv ℝ Z y₀ (eAxis 0) i.succ := by
    have hRead : HasFDerivAt (fun y => ρ (X y)*k (X y) i.succ)
        (((axisRead i.succ).comp (fderiv ℝ Z y₀)).comp (fderiv ℝ X x)) x := by
      change HasFDerivAt ((fun y : SpaceTimeModel => ρ y*k y i.succ) ∘ X) _ x
      exact (hZc i.succ).comp x hXd.hasFDerivAt
    rw [hRead.fderiv]
    change fderiv ℝ Z y₀ (fderiv ℝ X x (nullAreaWrittenAxis i)) i.succ = _
    rw [horizon_graph_horizontal_differential_read b hb i,map_add,map_smul]
    rfl
  rw [(horizon_actual_graph_defining_fderiv b x hb).2.fderiv]
  change (∑ i : Ix4, fderiv ℝ (fun y => ρ y*k y i) y₀ (eAxis i)) -
    (∑ i : Fin 3, fderiv ℝ (fun y => ρ (X y)*k (X y) i.succ) x (nullAreaWrittenAxis i)) =
    fderiv ℝ Z y₀ (eAxis 0) 0 - fderiv ℝ b x (nullAreaGraphProjection (fderiv ℝ Z y₀ (eAxis 0)))
  have hFace (i : Ix4) : fderiv ℝ (fun y => ρ y*k y i) y₀ (eAxis i) =
      fderiv ℝ Z y₀ (eAxis i) i := by rw [(hZc i).fderiv]; rfl
  simp only [hFace]
  rw [Fin.sum_univ_succ]
  simp_rw [hZA]
  rw [Finset.sum_add_distrib]
  conv_rhs =>
    rw [← nullArea_base_sum_smul_writtenAxis (nullAreaGraphProjection (fderiv ℝ Z y₀ (eAxis 0))),
      map_sum]
  simp only [map_smul,smul_eq_mul,nullAreaGraphProjection_apply]
  have hSum : ∑ i : Fin 3, fderiv ℝ b x (nullAreaWrittenAxis i) *
      fderiv ℝ Z y₀ (eAxis 0) i.succ =
      ∑ i : Fin 3, fderiv ℝ Z y₀ (eAxis 0) i.succ * fderiv ℝ b x (nullAreaWrittenAxis i) :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hSum]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_graph_horizontal_differential_read
#print axioms EMClassification.horizon_graph_weighted_divergence_transverse
