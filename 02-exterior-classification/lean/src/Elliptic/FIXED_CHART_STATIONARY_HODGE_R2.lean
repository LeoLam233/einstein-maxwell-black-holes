import TOD4_ORIGINAL_KOMAR_DUAL_STATIONARITY_R4
import TOD4_HODGE_ONE_EXPANSION_R4

/-! The source of the local §2 orientation is the chosen actual
chart, not a once-for-all orientation on the entire DOC. The
true stationary flow preserves its sign for times near zero. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators ContDiff Matrix
noncomputable section

def writtenFixedHodge (G B : Cov2) (s : ℝ) : Cov2 :=
  fun y i j => s*hodgeTwo G B y i j

theorem writtenFixedHodge_eq_physical (G B : Cov2) (s : ℝ) (x : SpaceTimeModel) :
    writtenFixedHodge G B s x = physicalPointDual (G x) (B x) s := by
  ext i j
  exact (physicalPointDual_eq_coord G B x s i j).symm

theorem writtenFixedHodge_skew (G B : Cov2) (s : ℝ) (q : SpaceTimeModel) (i j : Ix4) :
    writtenFixedHodge G B s q i j = -writtenFixedHodge G B s q j i := by
  have he (a b : Ix4) : leviCivita j i a b = -leviCivita i j a b := by
    have h := leviSlots_reindex (![i,j,a,b] : Ix4 → Ix4) (Equiv.swap (0 : Ix4) 1)
    simpa [leviSlots,Equiv.swap_apply_def,Equiv.Perm.sign_swap] using h
  unfold writtenFixedHodge hodgeTwo
  simp only [he,neg_mul,Finset.sum_neg_distrib,mul_neg,neg_neg]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem writtenFixedHodge_metricJet
    (g : MetricField M) (B : Cov2) (hg : SmoothTwoTensor g) (hLor : LorentzSignature g)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target) (s : ℝ)
    (hB : MetricJetAt B x) :
    MetricJetAt (writtenFixedHodge (coordTensor g p) B s) x := by
  let U := (extChartAt STModel p).target
  let G := coordTensor g p
  have hN := (isOpen_extChartAt_target p).mem_nhds hx
  have hD := actualMatrix_det_contDiffOn U G (actualWrittenMetric_coefficient_contDiffOn g hg p)
  have hdet : (G x).det < 0 := actualWritten_lorentz_det_negative g hLor p hx
  have hd0 : DifferentiableAt ℝ (fun y => (G y).det) x :=
    (hD.contDiffAt hN).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun y => Real.sqrt (-(G y).det)) x :=
    hd0.neg.sqrt (neg_ne_zero.mpr hdet.ne)
  have hR : DifferentiableAt ℝ (fun y => Real.sqrt (-(G y).det) / 2) x := by
    simpa only [div_eq_mul_inv,mul_comm] using hs.const_mul ((2:ℝ)⁻¹)
  have hI (i j : Ix4) : DifferentiableAt ℝ (fun y => ((G y)⁻¹) i j) x := by
    have h := actualMatrix_inverse_coefficient_contDiffOn U G
      (actualWrittenMetric_coefficient_contDiffOn g hg p)
      (fun z hz => (actualWritten_lorentz_det_negative g hLor p hz).ne) i j
    exact (h.contDiffAt hN).differentiableAt (by simp)
  have hA (a b : Ix4) : DifferentiableAt ℝ (fun z => raiseTwo G B z a b) x := by
    unfold raiseTwo
    apply DifferentiableAt.fun_sum
    intro c _
    apply DifferentiableAt.fun_sum
    intro d _
    exact ((hI a c).mul (hI b d)).mul (hB c d)
  intro i j
  change DifferentiableAt ℝ (fun y => s*hodgeTwo G B y i j) x
  unfold hodgeTwo
  apply DifferentiableAt.const_mul
  apply hR.mul
  apply DifferentiableAt.fun_sum
  intro a _
  apply DifferentiableAt.fun_sum
  intro b _
  exact (hA a b).const_mul _

theorem writtenFixedHodge_inherits_lie_zero
    (H : ClassificationInput (M:=M) (S:=S)) (B : Cov2)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (s : ℝ) (hs : s=1 ∨ s = -1) (hB : MetricJetAt B x)
    (hPull : ∀ᶠ t : ℝ in 𝓝 0,
      let G := chartWrittenFlow H.flow p
      let J := fluxTransferMatrix (fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x)
      B x = J.transpose*B (G (t,x))*J) (i j : Ix4) :
    lieTwo (fun y k => writtenGenerator H.flow p y k)
      (writtenFixedHodge (coordTensor H.g p) B s) x i j = 0 := by
  let e := extChartAt STModel p
  let W := chartWrittenFlow H.flow p
  let G := coordTensor H.g p
  let Q := writtenFixedHodge G B s
  let z := e.symm x
  have hφ : ContinuousAt (fun t : ℝ => H.flow.eval t z) 0 :=
    (H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hQ : H.flow.eval 0 z ∈ e.source := by rw [H.flow.zero]; exact e.map_target hx
  refine actualWrittenLie_of_localPullback H Q p x hx
    (writtenFixedHodge_metricJet H.g B H.g_smooth H.lorentz p x hx s hB) ?_ i j
  · intro a b
    filter_upwards [hφ.eventually ((isOpen_extChartAt_source p).mem_nhds hQ),
      actualFlowSpatial_det_pos_germ H p x hx,hPull] with t ht hdet hBt
    let L := fderiv ℝ (fun y : SpaceTimeModel => W (t,y)) x
    let J := fluxTransferMatrix L
    let y := W (t,x)
    have hy : y ∈ e.target := e.map_source ht
    have hMet : G x = J.transpose*G y*J := by
      ext a b
      rw [fluxTransferMatrix_pair,← chartB_axes G x a b]
      exact (actualWrittenTensor_pullback H.flow H.g H.metric_stationary p t x
        (eAxis a) (eAxis b) hx ht).symm
    have hPos : 0 < s*s*J.det := by
      rcases hs with hs' | hs' <;> simpa [hs'] using hdet
    have h : Q x = J.transpose*Q y*J := by
      change writtenFixedHodge G B s x = J.transpose*writtenFixedHodge G B s y*J
      rw [writtenFixedHodge_eq_physical,writtenFixedHodge_eq_physical]
      exact physicalPointDual_covariant _ _ _ _ J s s hs hs
        (actualWritten_lorentz_det_negative H.g H.lorentz p hy)
        (actualWritten_lorentz_det_negative H.g H.lorentz p hx) hMet hBt hPos
    have hh := congrArg (fun Q : FourMatrix => Q a b) h
    rw [fluxTransferMatrix_pair,←chartB_axes Q x a b] at hh
    exact hh.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.writtenFixedHodge_skew
#print axioms EMClassification.Tod4.writtenFixedHodge_metricJet
#print axioms EMClassification.Tod4.writtenFixedHodge_inherits_lie_zero