import integration_tod3.RestActualGraphWrittenHeight
import integration_tod3.RestActualAnnularCenteredSchauder

/-! Use the already proved annular derivative transport, at the actual
Cartesian radius and on the same physical old harmonic height. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_real_old_harmonic_height_pays_its_native_exterior_slope_and_hessian_from_the_same_rescaled_annuli
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (u : OrbitSpace H.flow H.outside→ℝ) (T B : ℝ) (T₀ : 0≤T)
    (tail : {x : SpaceModel | T<‖x‖}⊆e.target) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
    let w := fun r : ℝ=>restScaledAnnularCentered v 0 r
    ContMDiff CutModel RModel ∞ u →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀ r>T,∀ y : SpaceModel,‖y‖=1→∀ i : Ix3,
      |normCutSpatialPartial (w r) y i|≤B ∧
        ∀ j : Ix3,|normCutSpatialPartial (fun z=>normCutSpatialPartial (w r) z i) y j|≤B) →
    ∀ x : SpaceModel,T<‖x‖ → ∀ i : Ix3,
      |normCutSpatialPartial v x i|≤B/‖x‖ ∧
        ∀ j : Ix3,|normCutSpatialPartial (fun y=>normCutSpatialPartial v y i) x j|≤B/‖x‖^2 := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro v w uC ei price x hx i
  let r := ‖x‖
  let y : SpaceModel := r⁻¹ • x
  have rp : 0<r := T₀.trans_lt hx
  have ex : restScaledAnnularMap (0:SpaceModel) r y=x := by
    unfold restScaledAnnularMap y
    rw [zero_add,smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  have unit : ‖y‖=1 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
    exact inv_mul_cancel₀ rp.ne'
  have vC : ContDiffOn ℝ ∞ v e.target :=
    rest_mass_actual_original_graph_harmonic_height_is_same_smooth_scalar H τ D e u ei uC
  have xx : x∈e.target := tail hx
  have sm : ContDiffAt ℝ ∞ v (restScaledAnnularMap (0:SpaceModel) r y) := by
    rw [ex]
    exact (vC x xx).contDiffAt (e.open_target.mem_nhds xx)
  have germ : ∀ᶠ z in 𝓝 (restScaledAnnularMap (0:SpaceModel) r y),DifferentiableAt ℝ v z := by
    rw [ex]
    exact (e.open_target.eventually_mem xx).mono (fun z hz=>
      ((vC z hz).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp))
  have d := rest_actual_scaled_annular_direction v 0 y (endUnitAxis i) r (sm.differentiableAt (by simp))
  rw [ex] at d
  obtain ⟨a,b⟩ := price r hx y unit i
  change |graphDir (endUnitAxis i) (restScaledAnnularCentered v 0 r) y|≤B at a
  rw [d,abs_mul,abs_of_pos rp] at a
  refine ⟨(le_div_iff₀ rp).mpr (by rw [mul_comm]; exact a),?_⟩
  intro j
  have c := b j
  have d' := rest_actual_scaled_annular_Hessian v 0 y r (sm.of_le (by simp)) germ j i
  rw [ex] at d'
  change |graphCoreHessian (restScaledAnnularCentered v 0 r) y j i|≤B at c
  rw [d',abs_mul,abs_of_pos (pow_pos rp 2)] at c
  exact (le_div_iff₀ (pow_pos rp 2)).mpr (by rw [mul_comm]; exact c)

#print axioms the_real_old_harmonic_height_pays_its_native_exterior_slope_and_hessian_from_the_same_rescaled_annuli
end
end EMClassification.Tod3.RestHarmonic
