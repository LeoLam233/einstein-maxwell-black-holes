import INPUT_FOUNDATION
import STATIONARY_WRITTEN_CHART_CORE_R3
import CAUSAL_POSITIVE_AFFINE_PIECE_R3
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- A written segment on a single true extended chart target reopens as
an actual TimelikePiece. The extending function need only have its
specified derivative in the interior of the leg. -/
theorem actualTimelikePiece_of_inverseChart
    (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (z w : ℝ → SpaceTimeModel)
    (hct : ContinuousOn z (Icc (0 : ℝ) 1))
    (hmap : MapsTo z (Icc (0 : ℝ) 1) (extChartAt STModel p).target)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt z (w t) t)
    (hcone : ∀ t ∈ Ioo (0 : ℝ) 1,
      let e := extChartAt STModel p
      FutureTimelike g V (e.symm (z t))
        (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z t) (w t))) :
    TimelikePiece g V ((extChartAt STModel p).symm (z 0))
      ((extChartAt STModel p).symm (z 1)) := by
  let e := extChartAt STModel p
  refine ⟨e.symm ∘ z, rfl, rfl, (continuousOn_extChartAt_symm p).comp hct hmap, ?_⟩
  intro t ht
  have hd := hder t ht
  have hdm : MDifferentiableAt RModel 𝓘(ℝ, SpaceTimeModel) z t :=
    hd.differentiableAt.mdifferentiableAt
  have hs := mdifferentiableWithinAt_extChartAt_symm (I := STModel) (x := p)
    (hmap (Ioo_subset_Icc_self ht))
  rw [show Set.range STModel = Set.univ from by simp [STModel], mdifferentiableWithinAt_univ] at hs
  have hsm : MDifferentiableAt 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z t) := hs
  refine ⟨hsm.comp t hdm, ?_⟩
  have hOne : mfderiv RModel 𝓘(ℝ, SpaceTimeModel) z t
      (show TangentSpace RModel t from (1 : ℝ)) =
        (show TangentSpace 𝓘(ℝ, SpaceTimeModel) (z t) from w t) := by
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ (w t)
  have hcomp := congrArg
    (fun K : TangentSpace RModel t →L[ℝ] TVec (e.symm (z t)) =>
      K (show TangentSpace RModel t from (1 : ℝ)))
    (mfderiv_comp t hsm hdm)
  change velocity (e.symm ∘ z) t =
    mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z t)
      (mfderiv RModel 𝓘(ℝ, SpaceTimeModel) z t
        (show TangentSpace RModel t from (1 : ℝ))) at hcomp
  have hvel := hcomp.trans (congrArg
    (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z t)) hOne)
  change FutureTimelike g V (e.symm (z t)) (velocity (e.symm ∘ z) t)
  rw [hvel]
  exact hcone t ht

end EMClassification

open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Writing an actual manifold velocity in its actual extended chart,
and recovering the very same tangent by the inverse chart. -/
theorem chronologyActualForwardChartJet
    (c : ℝ → M) (p : M) (t : ℝ)
    (hc : MDifferentiableAt RModel STModel c t)
    (hx : c t ∈ (extChartAt STModel p).source) :
    let e := extChartAt STModel p
    let w : SpaceTimeModel :=
      mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (c t) (velocity c t)
    HasDerivAt (e ∘ c) w t ∧
      HEq (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (e (c t)) w) (velocity c t) := by
  let e := extChartAt STModel p
  have hx' : c t ∈ (chartAt SpaceTimeModel p).source := by
    simpa only [extChartAt_source] using hx
  have he : MDifferentiableAt STModel 𝓘(ℝ, SpaceTimeModel) e (c t) :=
    mdifferentiableAt_extChartAt (I := STModel) (x := p) hx'
  have hcomp := congrArg
    (fun K : TangentSpace RModel t →L[ℝ] TangentSpace 𝓘(ℝ, SpaceTimeModel) (e (c t)) =>
      K (show TangentSpace RModel t from (1 : ℝ)))
    (mfderiv_comp t he hc)
  constructor
  · have hd : DifferentiableAt ℝ (e ∘ c) t := (he.comp t hc).differentiableAt
    have h := hd.hasFDerivAt.hasDerivAt
    change mfderiv RModel 𝓘(ℝ, SpaceTimeModel) (e ∘ c) t
        (show TangentSpace RModel t from (1 : ℝ)) =
      mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (c t) (velocity c t) at hcomp
    rw [mfderiv_eq_fderiv] at hcomp
    change fderiv ℝ (e ∘ c) t 1 =
      (show SpaceTimeModel from mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (c t) (velocity c t)) at hcomp
    change HasDerivAt (e ∘ c)
      (show SpaceTimeModel from mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (c t) (velocity c t)) t
    rw [← hcomp]
    exact h
  · exact heq_of_eq (physicalTangent_chart_right_inverse_at_source p (c t) hx (velocity c t))

end EMClassification

open scoped Manifold BigOperators

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Choose the center frame from the actual original Lorentz form and the
actual chart differential. The normalization is an equality for the
original metric with both tangent arguments recovered on that same point. -/
theorem chronologyActualCenterLorentzFrame (g : MetricField M) (hg : LorentzSignature g)
    (p : M) :
    let e := extChartAt STModel p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel, ∀ u v : SpaceTimeModel,
      g (e.symm (e p))
        (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (e p) (L.symm u))
        (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (e p) (L.symm v)) =
      -(u 0 * v 0) + ∑ i : Fin 3, u i.succ * v i.succ := by
  let e := extChartAt STModel p
  let x := e.symm (e p)
  have hz : e p ∈ e.target := mem_extChartAt_target p
  have hx : x ∈ e.source := e.map_target hz
  obtain ⟨A,hA⟩ := hg x
  have hD : (show TVec x →L[ℝ] SpaceTimeModel from
      mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e x).IsInvertible :=
    isInvertible_mfderiv_extChartAt (I := STModel) (x := p) hx
  obtain ⟨D,hD⟩ := hD
  let L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel := D.symm.trans A
  refine ⟨L, ?_⟩
  intro u v
  let J : SpaceTimeModel →L[ℝ] TVec x :=
    mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (e p)
  have hRead (w : SpaceTimeModel) : J (L.symm w) = A.symm w := by
    change J (D (A.symm w)) = A.symm w
    have hd := congrArg
      (fun B : TVec x →L[ℝ] SpaceTimeModel => B (A.symm w)) hD
    exact (congrArg J hd).trans
      (physicalTangent_chart_right_inverse p (e p) hz (A.symm w))
  change g x (J (L.symm u)) (J (L.symm v)) = _
  rw [hRead, hRead, hA, A.apply_symm_apply, A.apply_symm_apply]

end EMClassification

open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

noncomputable def chronologyActualFramePoint (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ z : SpaceTimeModel) : M :=
  (extChartAt STModel p).symm (z₀+L.symm z)

noncomputable def chronologyActualFrameTangent (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ z : SpaceTimeModel) :
    SpaceTimeModel →L[ℝ] TVec (chronologyActualFramePoint p L z₀ z) :=
  let e := extChartAt STModel p
  let u := z₀+L.symm z
  (show SpaceTimeModel →L[ℝ] TVec (e.symm u) from
    mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm u).comp L.symm.toContinuousLinearMap

/-- The actual ambient g acting on two vectors at the same recovered
point, written in the fixed chart frame as a bundled bilinear form. -/
noncomputable def chronologyActualFrameMetric (g : MetricField M) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ z : SpaceTimeModel) :
    SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ :=
  let x := chronologyActualFramePoint p L z₀ z
  let J : SpaceTimeModel →L[ℝ] TVec x := chronologyActualFrameTangent p L z₀ z
  let G (u : SpaceTimeModel) : SpaceTimeModel →ₗ[ℝ] ℝ :=
    { toFun := fun v => g x (J u) (J v)
      map_add' := by
        intro v w
        change g x (J u) (J (v+w)) = g x (J u) (J v) + g x (J u) (J w)
        simp only [map_add]
      map_smul' := by
        intro q v
        change g x (J u) (J (q • v)) = q • g x (J u) (J v)
        simp only [map_smul] }
  let A : SpaceTimeModel →ₗ[ℝ] (SpaceTimeModel →L[ℝ] ℝ) :=
    { toFun := fun u => (G u).toContinuousLinearMap
      map_add' := by
        intro u v
        ext w
        change g x (J (u+v)) (J w) = g x (J u) (J w) + g x (J v) (J w)
        simp only [map_add, add_apply]
      map_smul' := by
        intro q u
        ext w
        change g x (J (q • u)) (J w) = q • g x (J u) (J w)
        simp only [map_smul, smul_apply] }
  A.toContinuousLinearMap

theorem chronologyActualFrameMetric_eval (g : MetricField M) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ z u v : SpaceTimeModel) :
    chronologyActualFrameMetric g p L z₀ z u v =
      g (chronologyActualFramePoint p L z₀ z)
        (chronologyActualFrameTangent p L z₀ z u)
        (chronologyActualFrameTangent p L z₀ z v) := rfl

noncomputable def chronologyActualFrameDirection
    (V : (x : M) → TVec x) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ z : SpaceTimeModel) : SpaceTimeModel :=
  let e := extChartAt STModel p
  let x := chronologyActualFramePoint p L z₀ z
  L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e x (V x))

theorem chronologyActualFrameDirection_readback [IsManifold STModel 1 M]
    (V : (x : M) → TVec x) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ z : SpaceTimeModel)
    (hz : z₀+L.symm z ∈ (extChartAt STModel p).target) :
    chronologyActualFrameTangent p L z₀ z (chronologyActualFrameDirection V p L z₀ z) =
      V (chronologyActualFramePoint p L z₀ z) := by
  let e := extChartAt STModel p
  let x := e.symm (z₀+L.symm z)
  let W : SpaceTimeModel := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e x (V x)
  let J : SpaceTimeModel →L[ℝ] TVec x :=
    mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (z₀+L.symm z)
  change J (L.symm (L W)) = V x
  exact (congrArg J (L.symm_apply_apply W)).trans
    (physicalTangent_chart_right_inverse p (z₀+L.symm z) hz (V x))

theorem chronologyActualFrame_coneReadback [IsManifold STModel 1 M]
    (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ z w : SpaceTimeModel)
    (hz : z₀+L.symm z ∈ (extChartAt STModel p).target) :
    FutureTimelike g V (chronologyActualFramePoint p L z₀ z)
        (chronologyActualFrameTangent p L z₀ z w) ↔
      chronologyActualFrameMetric g p L z₀ z w w < 0 ∧
      chronologyActualFrameMetric g p L z₀ z w
        (chronologyActualFrameDirection V p L z₀ z) < 0 := by
  unfold FutureTimelike
  rw [chronologyActualFrameMetric_eval, chronologyActualFrameMetric_eval,
    chronologyActualFrameDirection_readback V p L z₀ z hz]

end EMClassification

open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The fixed Lorentz-frame re-expression of actual chart coefficients
keeps the original full smooth scalar regularity. No continuity of a
family of Lorentz frames is required. -/
theorem chronologyFixedFrame_actualCoefficients_smooth
    (g : MetricField M) (hg : SmoothTwoTensor g) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ u v : SpaceTimeModel) :
    let e := extChartAt STModel p
    let atOld : SpaceTimeModel → SpaceTimeModel := fun z => z₀ + L.symm z
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
      (fun z => g (e.symm (atOld z))
        (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (atOld z) (L.symm u))
        (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (atOld z) (L.symm v)))
      (atOld ⁻¹' e.target) := by
  let e := extChartAt STModel p
  let atOld : SpaceTimeModel → SpaceTimeModel := fun z => z₀ + L.symm z
  have he : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) atOld :=
    contDiff_const.add L.symm.toContinuousLinearMap.contDiff
  exact (hg p (L.symm u) (L.symm v)).comp he.contDiffOn (fun _ hx => hx)

theorem chronologyFixedFrame_actualDirection_continuous
    (V : (x : M) → TVec x) (hV : ContinuousDirection V) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel) :
    let e := extChartAt STModel p
    let atOld : SpaceTimeModel → SpaceTimeModel := fun z => z₀ + L.symm z
    ContinuousOn (fun z => L (mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (e.symm (atOld z))
      (V (e.symm (atOld z))))) (atOld ⁻¹' e.target) := by
  let e := extChartAt STModel p
  let atOld : SpaceTimeModel → SpaceTimeModel := fun z => z₀ + L.symm z
  have he : Continuous atOld := continuous_const.add L.symm.continuous
  exact L.continuous.comp_continuousOn ((hV p).comp he.continuousOn (fun _ hx => hx))

end EMClassification

open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Restore a written fixed-frame leg as an original manifold curve with
the original physical cone and the actual source/target points. -/
theorem chronologyActualFrame_timelikePiece
    (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel)
    (z w : ℝ → SpaceTimeModel)
    (hct : ContinuousOn z (Icc (0 : ℝ) 1))
    (hmap : ∀ t ∈ Icc (0 : ℝ) 1, z₀+L.symm (z t) ∈ (extChartAt STModel p).target)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt z (w t) t)
    (hcone : ∀ t ∈ Ioo (0 : ℝ) 1,
      chronologyActualFrameMetric g p L z₀ (z t) (w t) (w t) < 0 ∧
      chronologyActualFrameMetric g p L z₀ (z t) (w t)
          (chronologyActualFrameDirection V p L z₀ (z t)) < 0) :
    TimelikePiece g V (chronologyActualFramePoint p L z₀ (z 0))
      (chronologyActualFramePoint p L z₀ (z 1)) := by
  let z' : ℝ → SpaceTimeModel := fun t => z₀+L.symm (z t)
  let w' : ℝ → SpaceTimeModel := fun t => L.symm (w t)
  refine actualTimelikePiece_of_inverseChart g V p z' w'
    (continuous_const.continuousOn.add (L.symm.continuous.comp_continuousOn hct))
    hmap ?_ ?_
  · intro t ht
    exact (L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hder t ht)).const_add z₀
  · intro t ht
    exact (chronologyActualFrame_coneReadback g V p L z₀ (z t) (w t)
      (hmap t (Ioo_subset_Icc_self ht))).mpr (hcone t ht)

theorem chronologyActualFrame_writtenJet
    (c : ℝ → M) (p : M) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (z₀ : SpaceTimeModel) (t : ℝ)
    (hc : MDifferentiableAt RModel STModel c t)
    (ht : c t ∈ (extChartAt STModel p).source) :
    let e := extChartAt STModel p
    HasDerivAt (fun s => L (e (c s)-z₀))
      (L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c t) (velocity c t))) t := by
  have hh := (chronologyActualForwardChartJet c p t hc ht).1
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hh.sub_const z₀)

end EMClassification

open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

noncomputable def chronologyActualFrameEncode (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel) (x : M) : SpaceTimeModel :=
  L (extChartAt STModel p x-z₀)

omit [IsManifold STModel 1 M] in
theorem chronologyActualFrame_affine_encode (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel) (x : M) :
    z₀+L.symm (chronologyActualFrameEncode p L z₀ x) = extChartAt STModel p x := by
  rw [chronologyActualFrameEncode,L.symm_apply_apply]
  abel

omit [IsManifold STModel 1 M] in
theorem chronologyActualFrame_point_encode (p x : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).source) :
    chronologyActualFramePoint p L z₀ (chronologyActualFrameEncode p L z₀ x) = x := by
  unfold chronologyActualFramePoint
  rw [chronologyActualFrame_affine_encode]
  exact (extChartAt STModel p).left_inv hx

theorem chronologyActualFrame_physicalConeEncode
    (g : MetricField M) (V : (x : M) → TVec x) (p x : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).source) (w : TVec x)
    (hw : FutureTimelike g V x w) :
    let z := chronologyActualFrameEncode p L z₀ x
    let u := L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) (extChartAt STModel p) x w)
    let B := chronologyActualFrameMetric g p L z₀ z
    B u u < 0 ∧ B u (chronologyActualFrameDirection V p L z₀ z) < 0 := by
  let e := extChartAt STModel p
  let z := chronologyActualFrameEncode p L z₀ x
  let u : SpaceTimeModel := L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e x w)
  have hz₁ : z₀+L.symm z = e x := chronologyActualFrame_affine_encode p L z₀ x
  have hz : z₀+L.symm z ∈ e.target := by
    rw [hz₁]
    exact e.map_source hx
  have hx₁ : chronologyActualFramePoint p L z₀ z = x :=
    chronologyActualFrame_point_encode p x L z₀ hx
  have hu : HEq (chronologyActualFrameTangent p L z₀ z u) w := by
    let W : SpaceTimeModel := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e x w
    let J (y : SpaceTimeModel) : SpaceTimeModel →L[ℝ] TVec (e.symm y) :=
      mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm y
    let y := z₀+L.symm z
    change HEq (J y (L.symm (L W))) w
    have hl := congrArg (J y) (L.symm_apply_apply W)
    have hj : HEq (J y W) (J (e x) W) := by
      change HEq (J (z₀+L.symm z) W) (J (e x) W)
      rw [hz₁]
    exact (heq_of_eq hl).trans (hj.trans
      (heq_of_eq (physicalTangent_chart_right_inverse_at_source p x hx w)))
  have hw' : FutureTimelike g V (chronologyActualFramePoint p L z₀ z)
      (chronologyActualFrameTangent p L z₀ z u) := by
    have inherit {x₁ x₂ : M} (he : x₁=x₂) (w₁ : TVec x₁) (w₂ : TVec x₂)
        (hh : HEq w₁ w₂) (h : FutureTimelike g V x₂ w₂) :
        FutureTimelike g V x₁ w₁ := by
      subst x₂
      cases hh
      exact h
    exact inherit hx₁ _ _ hu hw
  exact (chronologyActualFrame_coneReadback g V p L z₀ z u hz).mp hw'

end EMClassification

open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actualReverseVelocity (c : ℝ → M) (t : ℝ)
    (hc : MDifferentiableAt RModel STModel c (positiveAffineCut 1 0 t)) :
    velocity (c ∘ positiveAffineCut 1 0) t =
      -velocity c (positiveAffineCut 1 0 t) := by
  calc
    _ = ((0:ℝ)-1) • velocity c (positiveAffineCut 1 0 t) :=
      velocity_positiveAffineCut c 1 0 t hc
    _ = _ := by rw [zero_sub,neg_one_smul]

theorem actualTimelikePiece_reverse (g : MetricField M) (V : (x : M) → TVec x)
    {p q : M} (h : TimelikePiece g V p q) :
    TimelikePiece g (fun x => -V x) q p := by
  obtain ⟨c,h0,h1,hcont,hfuture⟩ := h
  let α := positiveAffineCut 1 0
  have hval (s : ℝ) : α s = 1-s := by
    dsimp [α,positiveAffineCut]
    ring
  have hα : Continuous α := continuous_const.add (continuous_const.mul continuous_id)
  have hC : MapsTo α (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    change 0 ≤ α t ∧ α t ≤ 1
    rw [hval]
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hα0 : α 0=1 := by rw [hval,sub_zero]
  have hα1 : α 1=0 := by rw [hval,sub_self]
  refine ⟨c ∘ α,(congrArg c hα0).trans h1,(congrArg c hα1).trans h0,
    hcont.comp hα.continuousOn hC,?_⟩
  intro t ht
  have hI : α t ∈ Ioo (0 : ℝ) 1 := by
    change 0 < α t ∧ α t < 1
    rw [hval]
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  obtain ⟨hc,hg⟩ := hfuture (α t) hI
  have hd : HasDerivAt α (-1) t := by
    have hh : HasDerivAt α (((0:ℝ)-1)*1) t :=
      ((hasDerivAt_id t).const_mul ((0:ℝ)-1)).const_add 1
    rw [show (((0:ℝ)-1)*1) = -1 by norm_num] at hh
    exact hh
  refine ⟨hc.comp t hd.differentiableAt.mdifferentiableAt,?_⟩
  have hrev : velocity (c ∘ α) t = -velocity c (α t) := actualReverseVelocity c t hc
  rw [hrev]
  simpa only [FutureTimelike,Function.comp_apply,map_neg,neg_apply,neg_neg] using hg

theorem actualChronological_reverse (g : MetricField M) (V : (x : M) → TVec x)
    {p q : M} (h : Chronological g V p q) :
    Chronological g (fun x => -V x) q p := by
  change Relation.TransGen (TimelikePiece g V) p q at h
  change Relation.TransGen (TimelikePiece g (fun x => -V x)) q p
  induction h with
  | single h => exact Relation.TransGen.single (actualTimelikePiece_reverse g V h)
  | tail _ h ih => exact (Relation.TransGen.single (actualTimelikePiece_reverse g V h)).trans ih

theorem actualChronological_reverse_iff (g : MetricField M) (V : (x : M) → TVec x)
    (p q : M) :
    Chronological g (fun x => -V x) q p ↔ Chronological g V p q := by
  constructor
  · intro h
    obtain h' := actualChronological_reverse g (fun x => -V x) h
    simpa only [neg_neg] using h'
  · exact actualChronological_reverse g V

theorem actualContinuousDirection_neg (V : (x : M) → TVec x) (hV : ContinuousDirection V) :
    ContinuousDirection (fun x => -V x) := by
  intro p
  let e := extChartAt STModel p
  have h := (hV p).neg
  refine h.congr ?_
  intro y _
  change mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (e.symm y) (-V (e.symm y)) =
    -(mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (e.symm y) (V (e.symm y)))
  exact map_neg _ _

end EMClassification

#print axioms EMClassification.actualTimelikePiece_of_inverseChart
#print axioms EMClassification.chronologyActualForwardChartJet
#print axioms EMClassification.chronologyActualCenterLorentzFrame
#print axioms EMClassification.chronologyActualFrameMetric_eval
#print axioms EMClassification.chronologyActualFrameDirection_readback
#print axioms EMClassification.chronologyActualFrame_coneReadback
#print axioms EMClassification.chronologyFixedFrame_actualCoefficients_smooth
#print axioms EMClassification.chronologyFixedFrame_actualDirection_continuous
#print axioms EMClassification.chronologyActualFrame_timelikePiece
#print axioms EMClassification.chronologyActualFrame_writtenJet
#print axioms EMClassification.chronologyActualFrame_affine_encode
#print axioms EMClassification.chronologyActualFrame_point_encode
#print axioms EMClassification.chronologyActualFrame_physicalConeEncode
#print axioms EMClassification.actualReverseVelocity
#print axioms EMClassification.actualTimelikePiece_reverse
#print axioms EMClassification.actualChronological_reverse
#print axioms EMClassification.actualChronological_reverse_iff
#print axioms EMClassification.actualContinuousDirection_neg
