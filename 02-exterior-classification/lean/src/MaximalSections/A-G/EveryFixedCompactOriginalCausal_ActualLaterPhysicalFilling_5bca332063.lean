import C30RTod5EachActualCofinalFilledDoubleRetainsItsOwnChosenOriginalCausalRimAndItsWholeSignedNativeConnectingBandsR4
import C30RTod5TheSameMatchedOriginalTimeInstallsExactlyItsChosenPhysicalEndFieldsInTheirOwnReceivingAnglesOnEveryLaterFillingR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}
variable {I:Type v}[Finite I]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => OrbitSpace H.flow H.outside
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Aw" => (Σ i:Idx,Ang i)

/-- Every fixed compact footprint of the actual original chronology
tubes is covered by an open set on which a later physical fill has
not changed the metric. This holds for its actual X,A,R choice,
not for independently transported rooms. It says nothing about
a uniform time cost of crossing the artificial joins. -/
theorem c30rTod5_any_true_fixed_compact_causal_footprint_lies_wholly_inside_every_later_same_physical_unchanged_filling
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (m:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B m L)
    (S:Set Q)(SC:IsCompact S):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    let e:=B.log
    let b(n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
    let c(n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
    let K(n:ℕ):Set Q:=c30rTod5SameOriginalCut e (c n)
    ∀ᶠ n in atTop,∃ (O:Set Q)(Ho:O⊆K n),
      IsOpen O ∧ S⊆O ∧
      ∀ (φ:Idx→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e (c n) φ)
        (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:K n→Q)) Q Aw Ω)
        (R:C30RTod5ActualSameTruncationShellRoster A L Idx),
        (∀i,StrictAnti (φ i) ∧ φ i (b n i)=1) →
        (∀i,R.side i=Subtype.val ⁻¹' (e i).source) →
        (∀i,
          let g := (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹
          let ε := c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)
          R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*ε/2 else ε)) →
        ∀q (W:q∈O),(⟨q,Ho W⟩:K n)∉R.baseClosed :=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite Idx
  intro e b c K
  filter_upwards [domains.2 S SC] with n exactFoot
  obtain ⟨O,Oo,SO,OK,inside⟩:=exactFoot
  refine ⟨O,OK,Oo,SO,?_⟩
  intro φ X A R price side scale q qO bad
  obtain ⟨i,rside,lehi⟩:=mem_iUnion.mp bad
  have E:q∈(e i).source:=by
    have t:=rside
    rw [side i] at t
    exact t
  have earlier:(e i q).1<b n i:=inside q qO i E
  have ph:1≤φ i ((e i q).1):=(price i).2.ge.trans ((price i).1.antitone earlier.le)
  have w:X.radius q=1:=by rw [X.exactClippedRadius i q E,min_eq_left (ph.trans (le_max_right _ _))]
  let h':=b n i+1/2
  have b':b n i<h':=by dsimp [h'];linarith
  have c':h'+Real.log 8<c n i:=by dsimp [h',c];linarith
  have small:=c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
     (c30rTod5IsOriginalAFLabel i) (b n i) h' (c n i) b' c'
  have hi:R.hi i<1:=((R.hiLtOpen i).trans_le (scale i).le).trans
        (small.2.2.2.2.2.2.2.2.1.trans small.2.2.2.2.2.2.2.2.2.1)
  change X.radius q≤R.hi i at lehi
  rw [w] at lehi
  exact hi.not_ge lehi
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_any_true_fixed_compact_causal_footprint_lies_wholly_inside_every_later_same_physical_unchanged_filling
