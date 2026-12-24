import TOD6_ACTUAL_HORIZON_MOVING_FRAME_R7
import TOD6_ACTUAL_HORIZON_WRITTEN_FUTURE_PAIR_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A target Lorentz orthonormal frame along the actual returns
yields the exact future time-angle lower bound. Orthogonality to
its time direction is nonnegative for the actual Lorentz metric. -/
theorem actual_horizon_return_gamma_ge_one (p : M) (τ : ℕ → ℝ)
    (hr : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p))
    (q : Fin 4 → SpaceTimeModel → SpaceTimeModel)
    (hG : let e := extChartAt STModel p
      let G := chartB (coordTensor H.g p)
      ∀ᶠ y in 𝓝 (e p), ∀ i j, G y (q i y) (q j y) =
        if i=j then horizonLorentzFrameSign i else 0)
    (hT : let e := extChartAt STModel p
      let dir := fun y => chartForward p (e.symm y) (H.timeDirection (e.symm y))
      ∀ᶠ y in 𝓝 (e p), ∃ r : ℝ, 0 < r ∧ q 0 y = r • dir y)
    (L : ℕ → SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hIso : let e := extChartAt STModel p
      let G := chartB (coordTensor H.g p)
      ∀ᶠ n in atTop, (L n).toContinuousLinearMap = fderiv ℝ (H.stationWrite (τ n) p p) (e p) ∧
        ∀ a b, G (e (H.flow.eval (τ n) p)) (L n a) (L n b) = G (e p) a b) :
    let e := extChartAt STModel p
    ∀ᶠ n in atTop, 1 ≤ -chartB (coordTensor H.g p) (e (H.flow.eval (τ n) p))
      (q 0 (e (H.flow.eval (τ n) p))) (L n (q 0 (e p))) := by
  let e := extChartAt STModel p
  let z := e p
  let G := chartB (coordTensor H.g p)
  let y := fun n => H.flow.eval (τ n) p
  let w := fun n => e (y n)
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hW : Tendsto w atTop (𝓝 z) :=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)).tendsto.comp hr
  have hChart : ∀ᶠ n in atTop, y n ∈ e.source := hr.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  obtain ⟨a,ha,ha'⟩ := hT.self_of_nhds
  have ha'' : q 0 z = a • chartForward p p (H.timeDirection p) := by
    change q 0 z = a • chartForward p (e.symm (e p)) (H.timeDirection (e.symm (e p))) at ha'
    rwa [e.left_inv hp] at ha'
  have hPunit : G z (q 0 z) (q 0 z) = -1 := by
    have h := hG.self_of_nhds 0 0
    change G z (q 0 z) (q 0 z) = if (0 : Fin 4) = 0 then horizonLorentzFrameSign 0 else 0 at h
    rw [h]
    norm_num [horizonLorentzFrameSign]
  filter_upwards [hIso,hW.eventually hT,hW.eventually hG,hChart] with n hL ht hG' hn
  obtain ⟨b,hb,hb'⟩ := ht
  have hb'' : q 0 (w n) = b • chartForward p (y n) (H.timeDirection (y n)) := by
    change q 0 (w n) = b • chartForward p (e.symm (e (y n))) (H.timeDirection (e.symm (e (y n)))) at hb'
    rwa [e.left_inv hn] at hb'
  have hVal : G (w n) (q 0 (w n)) (L n (q 0 z)) < 0 := by
    rw [ha'',hb'']
    change G (w n) _ ((L n).toContinuousLinearMap _) < 0
    rw [hL.1]
    exact H.actual_horizon_written_future_pair p (τ n) hn a b ha hb
  have hQunit : G (w n) (q 0 (w n)) (q 0 (w n)) = -1 := by
    simpa [horizonLorentzFrameSign] using hG' 0 0
  have hLunit : G (w n) (L n (q 0 z)) (L n (q 0 z)) = -1 :=
    (hL.2 _ _).trans hPunit
  let B := horizonForgetBilinear (G (w n))
  apply horizon_future_gamma_ge_one B (chartB_symm H.g H.lorentz p (w n))
    (q 0 (w n)) (L n (q 0 z)) hQunit hLunit hVal
  intro v hv
  have hSq := horizon_lorentz_frame_square_read
    (show Module.finrank ℝ SpaceTimeModel = 4 from finrank_euclideanSpace_fin)
    B (fun i => q i (w n)) hG' v
  rw [hv] at hSq
  simpa only [hSq,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_add] using
    (Finset.sum_nonneg (fun (i : Fin 3) (_ : i ∈ Finset.univ) =>
      sq_nonneg (B (q i.succ (w n)) v)))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_return_gamma_ge_one

