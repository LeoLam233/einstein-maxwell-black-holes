import CHRONOLOGY_NORMALIZED_ACTUAL_INTERVAL_R2
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import CHRONOLOGY_FIXED_CONE_GEOMETRY_R4
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The metric at the actual reopened center is flat in the chosen frame,
and the sign of its time vector is chosen from the actual time direction
rather than specified as additional input to the original chronology. -/
theorem chronologyActualCenter_frameAndFuture
    (g : MetricField M) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hV : ∀ x, g x (V x) (V x) < 0) (p : M) :
    let z₀ := extChartAt STModel p p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel, ∃ η : ℝ, η^2=1 ∧
      (∀ u v, chronologyActualFrameMetric g p L z₀ 0 u v = chronologyFlatForm u v) ∧
      chronologyActualFrameMetric g p L z₀ 0 (chronologyFixedTimeVector η)
          (chronologyFixedTimeVector η) < 0 ∧
      chronologyActualFrameMetric g p L z₀ 0 (chronologyFixedTimeVector η)
        (chronologyActualFrameDirection V p L z₀ 0) < 0 := by
  let e := extChartAt STModel p
  let z₀ := e p
  obtain ⟨L,hL'⟩ := chronologyActualCenterLorentzFrame g hL p
  have hz₀ : z₀+L.symm 0 ∈ e.target := by
    rw [map_zero,add_zero]
    exact mem_extChartAt_target p
  let A := chronologyActualFrameMetric g p L z₀ 0
  let v := chronologyActualFrameDirection V p L z₀ 0
  have hA (u w : SpaceTimeModel) : A u w = chronologyFlatForm u w := by
    rw [chronologyActualFrameMetric_eval]
    change g (e.symm (z₀+L.symm 0))
      (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (z₀+L.symm 0) (L.symm u))
      (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (z₀+L.symm 0) (L.symm w)) = _
    rw [map_zero,add_zero]
    exact hL' u w
  have hv : A v v < 0 := by
    rw [chronologyActualFrameMetric_eval, chronologyActualFrameDirection_readback V p L z₀ 0 hz₀]
    exact hV _
  rw [hA] at hv
  obtain ⟨η,hη,hpick⟩ := chronologyFlatForm_choose_futureTime v hv
  refine ⟨L,η,hη,hA,?_,?_⟩
  · rw [hA, chronologyFlatForm_pair_time, chronologyFixedTimeForm_eval]
    have hmul : η*η=1 := by simpa only [pow_two] using hη
    simp only [chronologyFixedTimeVector, PiLp.single_apply, ite_true]
    rw [hmul]
    norm_num
  · rw [hA]
    have hs (u w : SpaceTimeModel) : chronologyFlatForm u w = chronologyFlatForm w u := by
      simp only [chronologyFlatForm,mul_comm]
    rwa [hs]

end EMClassification

open Set
open scoped Manifold NNReal

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- All fixed-chart cone, coefficient and genuine chart-domain hypotheses
are paid from the actual ambient input at the true endpoint p. -/
theorem chronologyActualCenter_openingData
    (g : MetricField M) (hs : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hVc : ContinuousDirection V)
    (hV : ∀ x, g x (V x) (V x) < 0) (p : M) :
    let e := extChartAt STModel p
    let z₀ := e p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel, ∃ η : ℝ, η^2=1 ∧
    ∃ r > 0, ∃ C : ℝ≥0,
      let P := Metric.closedBall (0 : SpaceTimeModel) r
      let B := chronologyActualFrameMetric g p L z₀
      let v := chronologyActualFrameDirection V p L z₀
      (∀ z ∈ P, z₀+L.symm z ∈ e.target) ∧
      (∀ z ∈ P, B z (chronologyFixedTimeVector η) (chronologyFixedTimeVector η) < 0 ∧
        B z (chronologyFixedTimeVector η) (v z) < 0) ∧
      (∀ z ∈ P, ∀ u w, |B z u w-chronologyFlatForm u w| ≤ (1/4)*‖u‖*‖w‖) ∧
      (∀ i j : Fin 4, LipschitzOnWith C
        (fun z => B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
          (EuclideanSpace.basisFun (Fin 4) ℝ j)) P) := by
  let e := extChartAt STModel p
  let z₀ := e p
  obtain ⟨L,η,hη,hcenter,hfuture⟩ := chronologyActualCenter_frameAndFuture g hL V hV p
  let atOld : SpaceTimeModel → SpaceTimeModel := fun z => z₀+L.symm z
  let O := atOld ⁻¹' e.target
  let B := chronologyActualFrameMetric g p L z₀
  let v := chronologyActualFrameDirection V p L z₀
  have ho : IsOpen O :=
    (isOpen_extChartAt_target p).preimage (continuous_const.add L.symm.continuous)
  have h0 : 0 ∈ O := by
    change z₀+L.symm 0 ∈ e.target
    rw [map_zero,add_zero]
    exact mem_extChartAt_target p
  have hvc : ContinuousOn v O := chronologyFixedFrame_actualDirection_continuous V hVc p L z₀
  have hBc (i j : Fin 4) : ContDiffOn ℝ 1
      (fun z => B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) O := by
    have h := chronologyFixedFrame_actualCoefficients_smooth g hs p L z₀
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)
    exact h.of_le (by simp)
  obtain ⟨r,hr,C,hp,he,hclose,hcoeff⟩ :=
    chronologyWrittenOpeningNeighborhood B v O ho h0 hvc η hcenter hfuture hBc
  exact ⟨L,η,hη,r,hr,C,hp,he,hclose,hcoeff⟩

end EMClassification

open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The genuine final portion of an original piece stays in one actual
fixed frame and keeps its true written velocity and true strict cone. -/
theorem chronologyActualWrittenTailData
    (g : MetricField M) (V : (x : M) → TVec x)
    (c : ℝ → M) (hcont : ContinuousOn c (Icc (0:ℝ) 1))
    (hder : ∀ t ∈ Ioo (0:ℝ) 1, MDifferentiableAt RModel STModel c t ∧
      FutureTimelike g V (c t) (velocity c t))
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (r : ℝ) (hr : 0 < r) :
    let p := c 1
    let e := extChartAt STModel p
    let z₀ := e p
    let z := fun t => chronologyActualFrameEncode p L z₀ (c t)
    let w := fun t => L (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c t) (velocity c t))
    ∃ a ∈ Ioo (0:ℝ) 1,
      ContinuousOn z (Icc a 1) ∧
      (∀ t ∈ Icc a 1, c t ∈ e.source ∧ ‖z t‖ < r) ∧
      z 1 = 0 ∧
      (∀ t ∈ Ioo a 1, HasDerivAt z (w t) t ∧
        chronologyActualFrameMetric g p L z₀ (z t) (w t) (w t) < 0 ∧
        chronologyActualFrameMetric g p L z₀ (z t) (w t)
          (chronologyActualFrameDirection V p L z₀ (z t)) < 0) := by
  let p := c 1
  let e := extChartAt STModel p
  let z₀ := e p
  let F := chronologyActualFrameEncode p L z₀
  let U := e.source ∩ F ⁻¹' Metric.ball (0:SpaceTimeModel) r
  have hF : ContinuousOn F e.source :=
    L.continuous.comp_continuousOn ((continuousOn_extChartAt p).sub continuous_const.continuousOn)
  have hU : IsOpen U :=
    hF.isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hF0 : F p = 0 := by simp [F,chronologyActualFrameEncode,z₀,e]
  have hp : p ∈ U := by
    refine ⟨mem_extChartAt_source p,?_⟩
    change F p ∈ Metric.ball 0 r
    rw [hF0]
    exact Metric.mem_ball_self hr
  obtain ⟨a,ha,hca⟩ := chronologyLastSubinterval c U hcont hU hp
  have hca₁ : MapsTo c (Icc a 1) e.source := fun t ht => (hca ht).1
  have hc' : ContinuousOn c (Icc a 1) :=
    hcont.mono fun t ht => ⟨ha.1.le.trans ht.1,ht.2⟩
  refine ⟨a,ha,hF.comp hc' hca₁,?_,hF0,?_⟩
  · intro t ht
    refine ⟨(hca ht).1,?_⟩
    have h : F (c t) ∈ Metric.ball 0 r := (hca ht).2
    simpa only [Metric.mem_ball,dist_zero_right] using h
  · intro t ht
    obtain ⟨hc,hcone⟩ := hder t ⟨ha.1.trans ht.1,ht.2⟩
    have hx : c t ∈ e.source := hca₁ (Ioo_subset_Icc_self ht)
    exact ⟨chronologyActualFrame_writtenJet c p L z₀ t hc hx,
      chronologyActualFrame_physicalConeEncode g V p (c t) L z₀ hx (velocity c t) hcone⟩

end EMClassification

open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

theorem chronologyActualWrittenTime_positive
    (g : MetricField M) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hV : ∀ x, g x (V x) (V x) < 0)
    (p : M) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (z₀ z w : SpaceTimeModel) (η : ℝ) (hη : η^2=1)
    (hz : z₀+L.symm z ∈ (extChartAt STModel p).target)
    (hclose : ∀ u v, |chronologyActualFrameMetric g p L z₀ z u v-chronologyFlatForm u v| ≤
      (1/4)*‖u‖*‖v‖)
    (he : chronologyActualFrameMetric g p L z₀ z (chronologyFixedTimeVector η)
      (chronologyFixedTimeVector η) < 0 ∧
        chronologyActualFrameMetric g p L z₀ z (chronologyFixedTimeVector η)
          (chronologyActualFrameDirection V p L z₀ z) < 0)
    (hw : chronologyActualFrameMetric g p L z₀ z w w < 0 ∧
        chronologyActualFrameMetric g p L z₀ z w (chronologyActualFrameDirection V p L z₀ z) < 0) :
    0 < chronologyFixedTimeForm η w := by
  let B := chronologyActualFrameMetric g p L z₀ z
  let x := chronologyActualFramePoint p L z₀ z
  let J := chronologyActualFrameTangent p L z₀ z
  let e := chronologyFixedTimeVector η
  have hE : FutureTimelike g V x (J e) :=
    (chronologyActualFrame_coneReadback g V p L z₀ z e hz).mpr he
  have hW : FutureTimelike g V x (J w) :=
    (chronologyActualFrame_coneReadback g V p L z₀ z w hz).mpr hw
  have hrev : g x (V x) (J e) < 0 := by
    obtain ⟨A,hA⟩ := hL x
    have hsym : g x (V x) (J e) = g x (J e) (V x) := by
      rw [hA (V x) (J e),hA (J e) (V x)]
      simp only [mul_comm]
    exact hsym ▸ hE.2
  have hpair : B w e < 0 := chronologyActual_commonTimeDirection g hL x
    (V x) (J e) (J w) (hV x) hE.1 hW.1 hrev hW.2
  exact chronologyNearFrame_time_derivative_pos B η hη hclose w hw.1 hpair

end EMClassification

open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The original strict chronological chord in a common convex part of
the actual written chart. Its tangent is the actual displacement, not
the velocity of the preceding possibly non-C¹ continuing curve. -/
theorem chronologyActualFrame_chord
    (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel)
    (K : Set SpaceTimeModel) (hK : Convex ℝ K)
    (hmap : ∀ z ∈ K, z₀+L.symm z ∈ (extChartAt STModel p).target)
    (u v : SpaceTimeModel) (hu : u ∈ K) (hv : v ∈ K)
    (hcone : ∀ z ∈ K,
      chronologyActualFrameMetric g p L z₀ z (v-u) (v-u) < 0 ∧
      chronologyActualFrameMetric g p L z₀ z (v-u)
          (chronologyActualFrameDirection V p L z₀ z) < 0) :
    TimelikePiece g V (chronologyActualFramePoint p L z₀ u)
      (chronologyActualFramePoint p L z₀ v) := by
  let c : ℝ → SpaceTimeModel := fun t => u+t • (v-u)
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ K := by
    intro t ht
    have h : (1-t) • u+t • v ∈ K :=
      hK hu hv (sub_nonneg.mpr ht.2) ht.1 (by linarith)
    have he : c t = (1-t) • u+t • v := by
      simp only [c, sub_smul, smul_sub, one_smul]
      abel
    rw [he]
    exact h
  have hct : Continuous c :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hder (t : ℝ) : HasDerivAt c (v-u) t := by
    let A : ℝ →L[ℝ] SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (v-u)
    have hs (s : ℝ) : A s = s • (v-u) := rfl
    have hA : HasFDerivAt (fun s : ℝ => u + A s) A t := A.hasFDerivAt.const_add u
    have hA₁ : A (1 : ℝ) = v-u := ContinuousLinearMap.toSpanSingleton_apply_one ℝ (v-u)
    change HasDerivAt (fun s : ℝ => u + s • (v-u)) (v-u) t
    set_option backward.isDefEq.respectTransparency false in
      simpa only [hA₁,hs] using hA.hasDerivAt
  have hp := chronologyActualFrame_timelikePiece g V p L z₀ c (fun _ => v-u)
    hct.continuousOn (fun t ht => hmap (c t) (hstay t ht)) (fun t _ => hder t)
    (fun t ht => hcone (c t) (hstay t (Ioo_subset_Icc_self ht)))
  simpa [c] using hp

end EMClassification

#print axioms EMClassification.chronologyActualCenter_frameAndFuture
#print axioms EMClassification.chronologyActualCenter_openingData
#print axioms EMClassification.chronologyActualWrittenTailData
#print axioms EMClassification.chronologyActualWrittenTime_positive
#print axioms EMClassification.chronologyActualFrame_chord
