import integration_tod3.StationaryPrimitiveNormalized
import integration_tod3.StationaryPrimitiveChart
import integration_tod3.StationaryActualGenericChartMetric
import integration_tod3.StationaryActualPrimitiveAngleReceipts
import Mathlib.Analysis.Calculus.MeanValue

/-! The Poincaré primitive for the actual real stationary
two-form, read in the real chart with T=∂₀, including true (not
just differential) stationarity on its convex flow box. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryPrimitive StationaryRicci
open scoped ContDiff Topology
noncomputable section

theorem actual_zero_time_derivative_translation
    (U : Set SpaceTimeModel) (hU : Convex ℝ U) (f : SpaceTimeModel→ℝ)
    (hd : ∀ x∈U,DifferentiableAt ℝ f x)
    (hT : ∀ x∈U,(fderiv ℝ f x) (eAxis 0)=0) :
    translationInvariantOn (eAxis 0) f U := by
  intro r x hx hy
  let v := r • eAxis 0
  let l := fun t : ℝ=>x+t • v
  have hline (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : l t∈U := by
    have e : l t=thetaRay x (x+r • eAxis 0) t := by
      unfold l v thetaRay
      rw [add_sub_cancel_left]
    rw [e]
    exact thetaRay_convex U hU x _ hx hy t ht
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have eqL : (L : ℝ→SpaceTimeModel)=(fun t=>t • v) := by funext t; simp [L]
  have hl (t : ℝ) : HasDerivAt l v t := by
    have A := (show HasFDerivAt L L t from L.hasFDerivAt).hasDerivAt
    have B : HasDerivAt (fun t : ℝ=>t • v) v t := by
      simpa only [eqL,show L 1=v by simp [L]] using A
    exact B.const_add x
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivWithinAt (f ∘ l) 0 (Icc (0:ℝ) 1) t := by
    have K := (hd (l t) (hline t ht)).hasFDerivAt.comp_hasDerivAt t (hl t)
    have e : (fderiv ℝ f (l t)) v=0 := by simp [v,hT _ (hline t ht)]
    rw [e] at K
    exact K.hasDerivWithinAt
  have res := norm_image_sub_le_of_norm_deriv_le_segment_01' (C:=0) hz (fun _ _=>by simp)
  have eq : (f ∘ l) 1=(f ∘ l) 0 := sub_eq_zero.mp (norm_le_zero_iff.mp res)
  simpa [l,v] using eq

theorem actual_normalized_real_chart_primitive
    (Ω : Set SpaceTimeModel) (hΩ : IsOpen Ω) (hConv : Convex ℝ Ω)
    (o : SpaceTimeModel) (ho : o∈Ω) (hto : axisRead 0 o=0)
    (G : Cov2) (D : SpaceTimeModel→ℝ)
    (regG : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) Ω)
    (regD : ContDiffOn ℝ ∞ D Ω)
    (projΩ : ∀ y∈Ω,gaugeTimeProjection (axisRead 0) (eAxis 0) y∈Ω)
    (basicG : ∀ y∈Ω,∀ i j,G y i j=G (gaugeTimeProjection (axisRead 0) (eAxis 0) y) i j)
    (basicD : ∀ y∈Ω,D y=D (gaugeTimeProjection (axisRead 0) (eAxis 0) y))
    (hs : ∀ y∈Ω,∀ i j,G y i j= -G y j i)
    (hc : ∀ y∈Ω,∀ i j k,exteriorDerivative G y i j k=0)
    (hT : ∀ y∈Ω,∀ j,G y 0 j=chartPartial D y j) :
    ∃ w : SpaceTimeModel→V4,
      (∀ i,ContDiffOn ℝ ∞ (fun y=>w y i) Ω) ∧
      (∀ i,translationInvariantOn (eAxis 0) (fun y=>w y i) Ω) ∧
      (∀ y∈Ω,w y 0=1-D y) ∧
      (∀ y∈Ω,∀ i j,writtenZetaExterior w y i j=G y i j) := by
  have B := actual_chartMetricCLM_smooth G Ω regG
  have bd (y : SpaceTimeModel) (hy : y∈Ω) : DifferentiableAt ℝ (chartB G) y :=
    ((B y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hBG (y : SpaceTimeModel) (hy : y∈Ω) :
      chartB G y=chartB G (gaugeTimeProjection (axisRead 0) (eAxis 0) y) := by
    ext u v
    simp only [chartB_eval,basicG y hy]
  have hcon (y : SpaceTimeModel) (hy : y∈Ω) :
      chartB G y (eAxis 0)=fderiv ℝ D y := by
    apply ContinuousLinearMap.ext
    intro z
    calc
      chartB G y (eAxis 0) z =
          chartB G y (eAxis 0) (∑ j : Ix,z j • eAxis j) := by
            rw [show (∑ j : Ix,z j • eAxis j)=z from sum_smul_eAxis z]
      _ = fderiv ℝ D y (∑ j : Ix,z j • eAxis j) := by
        simp only [map_sum,map_smul,chartB_axes,hT y hy,chartPartial]
      _ = fderiv ℝ D y z := by rw [sum_smul_eAxis z]
  have hτ : axisRead 0 (eAxis 0)=1 := rfl
  obtain ⟨W,WS,Wread⟩ := actual_normalized_stationary_theta_primitive Ω hΩ hConv o (eAxis 0) ho
    (axisRead 0) hτ hto (chartB G) D B regD projΩ hBG basicD
    (fun y hy=>actual_chart_form_skew G y (hs y hy))
    (fun y hy a b c=>actual_chart_closed_cyclic G y (bd y hy) (hc y hy) a b c) hcon
  let w : SpaceTimeModel→V4 := fun y i=>W y (eAxis i)
  have hwd (y : SpaceTimeModel) (hy : y∈Ω) : DifferentiableAt ℝ W y :=
    ((WS y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have wS (i : Ix) : ContDiffOn ℝ ∞ (fun y=>w y i) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ (eAxis i)).contDiff.comp_contDiffOn WS
  refine ⟨w,wS,fun i=>actual_zero_time_derivative_translation Ω hConv (fun y=>w y i)
    (fun y hy=>((wS i y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)) ?_,
    fun y hy=>(Wread y hy).1,?_⟩
  · intro y hy
    change chartPartial (fun z=>W z (eAxis i)) y 0=0
    unfold chartPartial
    rw [Tod4.oneDerivative_axis W y (eAxis 0) (eAxis i) (hwd y hy),(Wread y hy).2.2]
    rfl
  · intro y hy i j
    change (fderiv ℝ (fun z=>W z (eAxis j)) y) (eAxis i)-
      (fderiv ℝ (fun z=>W z (eAxis i)) y) (eAxis j)=G y i j
    rw [Tod4.oneDerivative_axis W y (eAxis i) (eAxis j) (hwd y hy),
      Tod4.oneDerivative_axis W y (eAxis j) (eAxis i) (hwd y hy),
      (Wread y hy).2.1 (eAxis i) (eAxis j),chartB_axes]

#print axioms actual_zero_time_derivative_translation
#print axioms actual_normalized_real_chart_primitive
end
end EMClassification.Tod3.StationaryTransform

