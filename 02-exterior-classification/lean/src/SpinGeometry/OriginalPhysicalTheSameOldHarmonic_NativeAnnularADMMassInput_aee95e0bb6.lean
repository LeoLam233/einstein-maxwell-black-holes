import C30RSeatSpin.OriginalPhysicalTheSameOldHarmonicCartesianHeightTransportsItsOwnAnnularFirstAndSecondJetsBackWithoutChangingTheClockR2

/-! Cartesian decay of the same actual old harmonic height is sufficient
for its original normalized annular first and second jet inputs. The
written ADM chart and the height are literally the old ones. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_actual_old_harmonic_height_owns_its_native_uniform_annular_jets_from_its_same_Cartesian_first_and_second_decay
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (u : OrbitSpace H.flow H.outside→ℝ) (T B : ℝ) (T₀ : 0≤T)
    (tail : {x : SpaceModel|T<‖x‖}⊆e.target) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
    ContMDiff CutModel RModel ∞ u →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀x : SpaceModel,T<‖x‖→
      (∀i : Ix3,|graphDir (endUnitAxis i) v x|≤B/‖x‖) ∧
      ∀i j : Ix3,|graphCoreHessian v x i j|≤B/‖x‖^2) →
    ∀r>T,∀y : SpaceModel,‖y‖=1→∀i : Ix3,
      |normCutSpatialPartial (restScaledAnnularCentered v 0 r) y i|≤B ∧
      ∀j : Ix3,|normCutSpatialPartial (fun z=>normCutSpatialPartial (restScaledAnnularCentered v 0 r) z i) y j|≤B := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro v us ei decay r rt y unit i
  let x := restScaledAnnularMap (0:SpaceModel) r y
  have rp : 0<r := T₀.trans_lt rt
  have size : ‖x‖=r := by
    change ‖restScaledAnnularMap (0:SpaceModel) r y‖=r
    rw [restScaledAnnularMap,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos rp,unit,mul_one]
  have xt : x∈e.target := tail (show T<‖x‖ by rwa [size])
  have cv : ContDiffOn ℝ ∞ v e.target :=
    rest_mass_actual_original_graph_harmonic_height_is_same_smooth_scalar H τ D e u ei us
  have cx : ContDiffAt ℝ ∞ v x := (cv x xt).contDiffAt (e.open_target.mem_nhds xt)
  have germ : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ v z :=
    (e.open_target.eventually_mem xt).mono
      (fun z hz=>((cv z hz).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp))
  have price := decay x (by rwa [size])
  refine ⟨?_,?_⟩
  · change |graphDir (endUnitAxis i) (restScaledAnnularCentered v 0 r) y|≤B
    rw [rest_actual_scaled_annular_direction v 0 y (endUnitAxis i) r (cx.differentiableAt (by simp)),
      abs_mul,abs_of_pos rp]
    calc
      r*|graphDir (endUnitAxis i) v x| ≤ r*(B/‖x‖) := mul_le_mul_of_nonneg_left (price.1 i) rp.le
      _ = B := by rw [size]; field_simp [rp.ne']
  · intro j
    change |graphCoreHessian (restScaledAnnularCentered v 0 r) y j i|≤B
    rw [rest_actual_scaled_annular_Hessian v 0 y r (cx.of_le (by simp)) germ j i,
      abs_mul,abs_of_pos (pow_pos rp 2)]
    calc
      r^2*|graphCoreHessian v x j i| ≤ r^2*(B/‖x‖^2) :=
        mul_le_mul_of_nonneg_left (price.2 j i) (sq_nonneg r)
      _ = B := by rw [size]; field_simp [rp.ne']

#print axioms the_actual_old_harmonic_height_owns_its_native_uniform_annular_jets_from_its_same_Cartesian_first_and_second_decay
end
end EMClassification.Tod3.RestHarmonic
