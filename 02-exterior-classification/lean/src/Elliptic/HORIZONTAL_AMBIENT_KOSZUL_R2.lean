import TOD2_NORM_GAUSS_CHAIN_R2

/-! C30R projected connection in the nonintegrable horizontal planes.
This is the genuine ambient Levi-Civita derivative in the same chart;
the vertical commutators are retained in all three Koszul slots. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

def chartTrueFieldBracket (U V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel) :
    SpaceTimeModel := fderiv ℝ V x (U x) - fderiv ℝ U x (V x)

def chartFieldPairDeriv (G : Cov2)
    (U V W : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel) : ℝ :=
  fderiv ℝ (fun z => chartB G z (V z) (W z)) x (U x)

theorem trueAmbientMetric_pairDiff
    (G : Cov2) (x A : SpaceTimeModel) (M : MetricConnectionAt G x)
    (V W : SpaceTimeModel → SpaceTimeModel)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    fderiv ℝ (fun y => chartB G y (V y) (W y)) x A =
      chartB G x (normChartNabla G V x A) (W x) +
        chartB G x (V x) (normChartNabla G W x A) := by
  have h0 : normChartLine x A 0 = x := by simp [normChartLine]
  have hDv := norm_chart_line_differentiates V A hV
  have hDw := norm_chart_line_differentiates W A hW
  have hG := (((M.B.differentiableAt (by decide)).clm_apply hV).clm_apply hW)
  have H := M.pair_deriv (normChartLine_jet x A) h0 hDv hDw
  have H' := (norm_chart_line_differentiates _ A hG).unique H
  simpa only [Function.comp_apply,h0,normChartNabla] using H'

theorem trueAmbientTorsion_reads_fieldBracket
    (G : Cov2) (x : SpaceTimeModel) (M : MetricConnectionAt G x)
    (U V : SpaceTimeModel → SpaceTimeModel) :
    normChartNabla G V x (U x) - normChartNabla G U x (V x) =
      chartTrueFieldBracket U V x := by
  unfold normChartNabla chartTrueFieldBracket
  rw [M.torsion (U x) (V x)]
  abel

theorem actualAmbientKoszul_in_moving_fields
    (G : Cov2) (x : SpaceTimeModel) (M : MetricConnectionAt G x)
    (U V W : SpaceTimeModel → SpaceTimeModel)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    2*chartB G x (normChartNabla G V x (U x)) (W x) =
      chartFieldPairDeriv G U V W x + chartFieldPairDeriv G V W U x -
        chartFieldPairDeriv G W U V x +
          chartB G x (chartTrueFieldBracket U V x) (W x) -
          chartB G x (chartTrueFieldBracket V W x) (U x) +
          chartB G x (chartTrueFieldBracket W U x) (V x) := by
  unfold chartFieldPairDeriv
  rw [trueAmbientMetric_pairDiff G x (U x) M V W hV hW,
      trueAmbientMetric_pairDiff G x (V x) M W U hW hU,
      trueAmbientMetric_pairDiff G x (W x) M U V hU hV,
      ← trueAmbientTorsion_reads_fieldBracket G x M U V,
      ← trueAmbientTorsion_reads_fieldBracket G x M V W,
      ← trueAmbientTorsion_reads_fieldBracket G x M W U]
  simp only [map_sub,sub_apply]
  rw [M.symm (V x),M.symm (W x),M.symm (U x)]
  ring

def horizontalCoordinateKoszul (D : Ix3 → Ix3 → Ix3 → ℝ) (i j k : Ix3) : ℝ :=
  (D i j k+D j k i-D k i j)/2

theorem actualHorizontalProjectedConnection
    (G : Cov2) (x : SpaceTimeModel) (M : MetricConnectionAt G x)
    (Y : SpaceTimeModel → SpaceTimeModel) (e : Ix3 → SpaceTimeModel → SpaceTimeModel)
    (D : Ix3 → Ix3 → Ix3 → ℝ) (Ω : Ix3 → Ix3 → ℝ)
    (hE : ∀ i, DifferentiableAt ℝ (e i) x)
    (hD : ∀ i j k, chartFieldPairDeriv G (e i) (e j) (e k) x = D i j k)
    (hΩ : ∀ i j, chartTrueFieldBracket (e i) (e j) x = Ω i j • Y x)
    (i j k : Ix3) :
    let X := fun i => chartB G x (Y x) (e i x)
    chartB G x (normChartNabla G (e j) x (e i x)) (e k x) -
      horizontalCoordinateKoszul D i j k =
      (Ω i j*X k-Ω j k*X i+Ω k i*X j)/2 := by
  dsimp only
  have hc := actualAmbientKoszul_in_moving_fields G x M (e i) (e j) (e k) (hE i) (hE j) (hE k)
  simp only [hD,hΩ,map_smul,smul_apply,smul_eq_mul] at hc
  unfold horizontalCoordinateKoszul
  linarith only [hc]

theorem actualHorizontalNormal_skew
    (G : Cov2) (x : SpaceTimeModel) (M : MetricConnectionAt G x)
    (Y n : SpaceTimeModel → SpaceTimeModel) (e : Ix3 → SpaceTimeModel → SpaceTimeModel)
    (Ω : Ix3 → Ix3 → ℝ) (L : ℝ)
    (hN : DifferentiableAt ℝ n x) (hE : ∀ i, DifferentiableAt ℝ (e i) x)
    (orth : ∀ᶠ z in 𝓝 x, ∀ i, chartB G z (n z) (e i z) = 0)
    (hY : chartB G x (n x) (Y x) = -L)
    (hΩ : ∀ i j, chartTrueFieldBracket (e i) (e j) x = Ω i j • Y x)
    (i j : Ix3) :
    chartB G x (normChartNabla G n x (e i x)) (e j x) -
      chartB G x (normChartNabla G n x (e j x)) (e i x) = L*Ω i j := by
  have h0 (k : Ix3) : (fun z => chartB G z (n z) (e k z)) =ᶠ[𝓝 x] fun _ => 0 :=
    orth.mono (fun _ h => h k)
  have H (i j : Ix3) :
      chartB G x (normChartNabla G n x (e i x)) (e j x) +
        chartB G x (n x) (normChartNabla G (e j) x (e i x)) = 0 := by
    have h := trueAmbientMetric_pairDiff G x (e i x) M n (e j) hN (hE j)
    rw [(h0 j).fderiv_eq] at h
    simpa using h.symm
  have hBr := congrArg (chartB G x (n x)) (trueAmbientTorsion_reads_fieldBracket G x M (e i) (e j))
  rw [hΩ] at hBr
  simp only [map_sub,map_smul,smul_eq_mul,hY] at hBr
  linarith only [H i j,H j i,hBr]

theorem actualHorizontalNormal_symmetric_split
    (G : Cov2) (x : SpaceTimeModel) (M : MetricConnectionAt G x)
    (Y n : SpaceTimeModel → SpaceTimeModel) (e : Ix3 → SpaceTimeModel → SpaceTimeModel)
    (Ω : Ix3 → Ix3 → ℝ) (L : ℝ)
    (hN : DifferentiableAt ℝ n x) (hE : ∀ i, DifferentiableAt ℝ (e i) x)
    (orth : ∀ᶠ z in 𝓝 x, ∀ i, chartB G z (n z) (e i z) = 0)
    (hY : chartB G x (n x) (Y x) = -L)
    (hΩ : ∀ i j, chartTrueFieldBracket (e i) (e j) x = Ω i j • Y x)
    (i j : Ix3) :
    let A := fun i j => chartB G x (normChartNabla G n x (e i x)) (e j x)
    A i j = (A i j+A j i)/2+L*Ω i j/2 := by
  have hk := actualHorizontalNormal_skew G x M Y n e Ω L hN hE orth hY hΩ i j
  dsimp only
  linarith only [hk]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualAmbientKoszul_in_moving_fields
#print axioms EMClassification.Tod4.actualHorizontalProjectedConnection
#print axioms EMClassification.Tod4.actualHorizontalNormal_skew
#print axioms EMClassification.Tod4.actualHorizontalNormal_symmetric_split
