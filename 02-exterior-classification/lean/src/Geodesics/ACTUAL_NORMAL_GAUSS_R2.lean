import GEODESIC_ACTUAL_NORMAL_JACOBI
import GEODESIC_ACTUAL_NORMAL_ENERGY

open Set Filter
open scoped Topology ContDiff Manifold
namespace EMClassification

namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    {A : ActualChartIVP G O z} (B : ActualNormalBox A) {x v : SpaceTimeModel}

theorem energy_at (hg : RegularWrittenMetric G O) (hx : x ∈ Metric.ball z B.r)
    (hv : ‖v‖ < B.δ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let c := A.unitArc (x,v)
    chartB G (c t).1 (c t).2 (c t).2 = chartB G x v v := by
  have he := (A.unitArc_true (B.src x hx v hv).2).energy hg ht
  rw [A.unitArc_zero] at he
  exact he

/-- Differentiate the conserved scalar energy in initial velocity.
The mixed derivative is the one computed by the actual exponential. -/
theorem pairing_variation (hG : RegularSpray G O) (hg : RegularWrittenMetric G O)
    (hx : x ∈ Metric.ball z B.r) (hv : ‖v‖ < B.δ)
    (w : SpaceTimeModel) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let c := A.unitArc (x,v)
    HasDerivAt (fun r => chartB G (c r).1 (A.Jacobi x v w r) (c r).2)
      (chartB G x w v) t := by
  let c := A.unitArc (x,v)
  let V := fun s : ℝ => v + s • w
  let P := fun s : ℝ => (A.unitArc (x,V s) t).1
  let Q := fun s : ℝ => (A.unitArc (x,V s) t).2
  have hV0 : V 0 = v := by simp [V]
  have hP0 : P 0 = (c t).1 := by unfold P; rw [hV0]
  have hQ0 : Q 0 = (c t).2 := by unfold Q; rw [hV0]
  have ht' : t ∈ Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl ht
  have hc : TrueGeodesicArc G O c (Icc (-1:ℝ) 1) := A.unitArc_true (B.src x hx _ hv).2
  have hxO : x ∈ O := by
    have h := (hc 0 (by norm_num)).1
    unfold c at h
    rw [A.unitArc_zero] at h
    exact h
  have hP : P 0 ∈ O := hP0.symm ▸ (hc t ht').1
  obtain ⟨h1,h2,h3⟩ := B.mixed_jet hG hx hv w t ht'
  have hE : (fun s => chartB G (P s) (Q s) (Q s)) =ᶠ[𝓝 (0:ℝ)]
      (fun s => chartB G x (V s) (V s)) := by
    have hn : ∀ᶠ s in 𝓝 (0:ℝ), ‖V s‖ < B.δ := by
      have hvv : Continuous V := continuous_const.add (continuous_id.smul continuous_const)
      exact hvv.norm.continuousAt.eventually (gt_mem_nhds (by change ‖V 0‖ < B.δ; rw [hV0];exact hv))
    filter_upwards [hn] with s hs
    exact B.energy_at hg hx hs ht
  have hinit : HasDerivAt V w 0 := by
    simpa only [V,id_eq,one_smul] using
      (((hasDerivAt_id (0:ℝ)).smul_const w).const_add v)
  have hj := chartB_along G P Q Q (hg _ hP).1 h1 h2 h2
  have hi := chartB_along G (fun _ => x) V V (hg _ hxO).1
    (hasDerivAt_const (0:ℝ) x) hinit hinit
  have he := hj.unique (hi.congr_of_eventuallyEq hE)
  have hzero : chartDB G x 0 v v = 0 := by simp [chartDB]
  rw [hP0,hQ0,hV0,hzero,(hg x hxO).2.2 v w,
    (hg _ (hc t ht').1).2.2 (c t).2 (A.JacobiDot x v w t)] at he
  have hd := hc.pairing_jet hg ht' h3
  have hval : chartDB G (c t).1 (A.Jacobi x v w t) (c t).2 (c t).2 / 2 +
      chartB G (c t).1 (A.JacobiDot x v w t) (c t).2 = chartB G x w v := by
    linarith only [he]
  rw [hval] at hd
  exact hd

/-- Gauss' identity for this actual local exponential, including
timelike, null and spacelike radial directions. -/
theorem gauss (hG : RegularSpray G O) (hg : RegularWrittenMetric G O)
    (hx : x ∈ Metric.ball z B.r) (hv : ‖v‖ < B.δ) (w : SpaceTimeModel) :
    chartB G (A.endpoint x v) (fderiv ℝ (A.endpoint x) v v) (fderiv ℝ (A.endpoint x) v w) =
      chartB G x v w := by
  let c := A.unitArc (x,v)
  let F := fun t => chartB G (c t).1 (A.Jacobi x v w t) (c t).2
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (chartB G x w v) t :=
    B.pairing_variation hG hg hx hv w ht
  have h0 : F 0 = 0 := by simp [F,A.Jacobi_zero]
  have h1 := actualNormalGauss_scalarEndpoint F (chartB G x w v)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) h0
  have hc := A.unitArc_true (B.src x hx v hv).2
  have hrad : fderiv ℝ (A.endpoint x) v v = (c 1).2 := by
    have h := B.radial_deriv hG hx hv 1 (by norm_num)
    rw [one_smul] at h
    exact h
  have he : A.endpoint x v = (c 1).1 := (A.unitArc_one (B.src x hx _ hv).2).symm
  have hxO : x ∈ O := by
    have h := (hc 0 (by norm_num)).1
    rw [A.unitArc_zero] at h
    exact h
  unfold F at h1
  rw [A.Jacobi_one] at h1
  rw [he,hrad,(hg _ (hc 1 (by norm_num)).1).2.2 (c 1).2 _,h1,(hg _ hxO).2.2]

end ActualNormalBox

/-- All hypotheses of the local construction are now discharged on
the original coordinate metric in an arbitrary prescribed open chart
region; in particular the endpoint identity is obtained directly from
the spacetime data, not from any normal-neighborhood assumption. -/
theorem actualNormalBox_gauss_exists
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (p : M) (O : Set SpaceTimeModel) (ho : IsOpen O)
    (hsub : O ⊆ (extChartAt STModel p).target) (z : SpaceTimeModel) (hz : z ∈ O) :
    let G := coordTensor g p
    ∃ (A : ActualChartIVP G O z) (B : ActualNormalBox A),
      ∀ x ∈ Metric.ball z B.r, ∀ v : SpaceTimeModel, ‖v‖ < B.δ →
      ∀ w : SpaceTimeModel,
        chartB G (A.endpoint x v) (fderiv ℝ (A.endpoint x) v v) (fderiv ℝ (A.endpoint x) v w) =
          chartB G x v w := by
  obtain ⟨A⟩ := actualChartIVP_exists g hg hL p O ho hsub z hz
  obtain ⟨B⟩ := A.normalBox_exists
  exact ⟨A,B,fun _ hx _ hv => B.gauss (actualWritten_regularSpray g hg hL p hsub)
    (actualRegularWrittenMetric g hg hL p hsub) hx hv⟩

end EMClassification
#print axioms EMClassification.ActualNormalBox.energy_at
#print axioms EMClassification.ActualNormalBox.pairing_variation
#print axioms EMClassification.ActualNormalBox.gauss
#print axioms EMClassification.actualNormalBox_gauss_exists
