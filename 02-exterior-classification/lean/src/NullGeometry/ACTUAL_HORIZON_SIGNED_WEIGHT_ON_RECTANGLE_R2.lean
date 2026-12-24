import TOD6_ACTUAL_HORIZON_AFFINE_CONORMAL_SIGN_R2
import TOD6_HORIZON_AFFINE_SCREEN_TIME_INDEPENDENT_R2
import TOD6_HORIZON_ACTUAL_UPPER_SURFACE_AFFINE_COMPRESSED
import TOD6_ACTUAL_HORIZON_TARGET_SCREEN_AREA_POSITIVE
import TOD6_HORIZON_UPPER_GRAPH_PARAMETER_RECTANGLE_R2

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- In one closed parameter rectangle on the true upper support,
the signed weight in the conormal formula depends only on the same
two screen labels. The physical affine chart uses the same W, not
a replacement immersed null graph. -/
theorem actual_horizon_signed_weight_on_rectangle
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target) (hz : z ∈ O)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hT : chartB (coordTensor H.g p) z (L (eAxis 0)) (L (eAxis 0)) < 0)
    (U V T K' U' V' : SpaceTimeModel)
    (hGram : HorizonScreenGram (chartB (coordTensor H.g p) z) T K' U' V')
    (Ω : Set SpaceModel) (hΩ : IsOpen Ω) (h₀ : (0 : SpaceModel) ∈ Ω) :
    let G := coordTensor H.g p
    let P := horizonScreenParameterCLM 0 U V
    let P' := horizonScreenParameterCLM K' U' V'
    let W := fun y => A.exp (z,P' y)
    let j := fun y => A.exp (z,P y)
    let W' := fun y => L.symm (W y-z)
    let G' := nullFluxBoxMetric G z L
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let gW := fun x i j => immersionMetric G' W' x (Q i) (Q j)
    let Δ := fun x => rayGramDet (gW x 1 1) (gW x 1 2) (gW x 2 2)
    let κ := fun x => chartB G' (W' x) (eAxis 0) (fderiv ℝ W' x (Q 0))
    (∀ x ∈ Ω, (z,P x) ∈ A.domain ∧ (z,P' x) ∈ A.domain ∧
      ∀ a b, immersionMetric G W x a b = immersionMetric G j x a b) →
    ∃ r > 0, ∃ w : LabelPlane → ℝ, ∀ t ∈ Icc (-r) r, ∀ y ∈ closedBall (0 : LabelPlane) r,
      let x := rayParameterFrame (t,y)
      x ∈ Ω ∧ κ x ≠ 0 ∧ 0 < Δ x ∧
      (∀ i, gW x 0 i = 0) ∧ (|κ x| / κ x) * Real.sqrt (Δ x) = w y := by
  dsimp only
  intro hD
  let G := coordTensor H.g p
  let P := horizonScreenParameterCLM 0 U V
  let P' := horizonScreenParameterCLM K' U' V'
  let W := fun x => A.exp (z,P' x)
  let j := fun x => A.exp (z,P x)
  let W' := fun x => L.symm (W x-z)
  let G' := nullFluxBoxMetric G z L
  let Q := EuclideanSpace.basisFun (Fin 3) ℝ
  let R := horizonScreenCompression 0
  let gW := fun x i j => immersionMetric G' W' x (Q i) (Q j)
  let Δ := fun x => rayGramDet (gW x 1 1) (gW x 1 2) (gW x 2 2)
  let κ := fun x => chartB G' (W' x) (eAxis 0) (fderiv ℝ W' x (Q 0))
  have hRead (x : SpaceModel) (hx : x ∈ Ω) (a b : SpaceModel) :
      immersionMetric G' W' x a b = immersionMetric G j (R x) (R a) (R b) :=
    horizon_actual_upper_surface_affine_compressed A L U V K' U' V' x
      (hD x hx).1 (hD x hx).2.1 (hD x hx).2.2 a b
  have hNear : ∀ᶠ x in 𝓝 (0 : SpaceModel), x ∈ Ω := hΩ.eventually_mem h₀
  have hK := (H.actual_horizon_affine_conormal_sign p A hO hz L hT T K' U' V' hGram).2
  have hΔ := H.actual_horizon_target_screen_area_positive p A (hO hz) T K' U' V' hGram
  have hGood : ∀ᶠ x in 𝓝 (0:SpaceModel),
      x ∈ Ω ∧ κ x ≠ 0 ∧ |κ x|/κ x = |κ 0|/κ 0 ∧ 0 < Δ x := by
    filter_upwards [hNear,hK,hΔ] with x hx hk hd
    have hW := (horizon_true_exp_parameter_c2 A P' (hD x hx).2.1).differentiableAt (by decide)
    have hA (a b : Fin 3) : gW x a b = immersionMetric G W x (Q a) (Q b) :=
      horizon_affine_box_immersionMetric G z L W x hW _ _
    refine ⟨hx,hk.1,hk.2,?_⟩
    dsimp only [Δ]
    rw [hA,hA,hA]
    exact hd
  obtain ⟨r,hr,hRect⟩ := horizon_parameter_closed_rectangle_of_germ _ hGood
  let w := fun y => (|κ 0|/κ 0) * Real.sqrt (Δ (rayParameterFrame (0,y)))
  refine ⟨r,hr,w,?_⟩
  intro t ht y hy
  let x := rayParameterFrame (t,y)
  let d := rayParameterFrame (0,y)
  have htd := hRect t ht y hy
  have hzd := hRect 0 (show (0:ℝ) ∈ Icc (-r) r from ⟨by linarith,hr.le⟩) y hy
  have hAxis : Q 0 = nullAreaWrittenAxis 0 := by
    dsimp [Q]
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hR0 : R (Q 0) = 0 := by
    rw [hAxis]
    exact (horizonScreenCompression_apply_axis 0).1.trans (zero_smul ℝ _)
  refine ⟨htd.1,htd.2.1,htd.2.2.2,?_,?_⟩
  · intro i
    change immersionMetric G' W' x (Q 0) (Q i) = 0
    rw [hRead x htd.1,hR0]
    simp only [immersionMetric,map_zero,zero_apply]
  · change (|κ x|/κ x)*Real.sqrt (Δ x) = w y
    have he : Δ x = Δ d :=
      horizon_affine_screen_determinant_time_independent G G' j W' t 0 y
        (hRead x htd.1) (hRead d hzd.1)
    rw [htd.2.2.1,he]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_signed_weight_on_rectangle