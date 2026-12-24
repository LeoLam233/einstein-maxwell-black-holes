import C30RTod5OnePhysicalFutureColumnOrientsTheWholeTrueSharpGraphWithoutTemporalStationaryTimeR3
import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3

/-! In the compact true comparison block, once the one chosen late
graph is temporal at all nearby parameters, it has the same future
sign there automatically. The exact moving future column of the
actual filled family is continuous in parameter. No comparison
between that column and a different original time direction is
required for this sign. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

private theorem same_comparison_clock_true_derivative_at_any_height
    (w : SpaceModel→ℝ) (c : ℝ) (z u : SpaceTimeModel)
    (W : DifferentiableAt ℝ w (actualAxisRepack z).2) :
    fderiv ℝ (c30rTod5TrueComparisonClock w c) z u=
      (actualAxisRepack u).1-fderiv ℝ w (actualAxisRepack z).2 (actualAxisRepack u).2 := by
  let L := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  have w' : HasFDerivAt (w ∘ L) ((fderiv ℝ w (L z)).comp L) z :=
    W.hasFDerivAt.comp z L.hasFDerivAt
  have df := (((axisRead 0).hasFDerivAt.sub w').add_const c).fderiv
  change fderiv ℝ (c30rTod5TrueComparisonClock w c) z u=
    (axisRead 0) u-(fderiv ℝ w (L z)) (L u)
  exact congrArg (fun k : SpaceTimeModel→L[ℝ]ℝ=>k u) df

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [PreconnectedSpace B]

/-- One actual late height supplies the positive sign for its very
same comparison clock at all allowed parameters and all stationary
heights of this physical tile. The seed uses the genuine normalized
maximal graph's already determined future cone, not a new sign. -/
theorem c30rTod2_the_same_late_reference_graph_clock_keeps_its_actual_future_sign_for_the_same_continuous_filled_columns
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (J : Set ℝ) (Jc : IsPreconnected J)
    (C : ∀ r∈J,C30RTod5PhysicalFutureAffineColumn A F r)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) (v : ℝ→SpaceModel)
    (vC : ContinuousOn v J)
    (read : ∀ r (R : r∈J),(C r R).v p y=v r)
    (r₀ : ℝ) (h₀ : r₀∈J) (w : B→ℝ)
    (WC : ∀ q,ContDiffOn ℝ 2 (w∘(A.chart q).symm) (A.chart q).target)
    (P : (F.nativeSharp r₀).pressureAdmissible 0 w)
    (Lor : ∀ r∈J,∀ p y,y∈(A.chart p).target→
      ∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (initial : ∃ q : B,
      let z := actualFillingNativeADMRead q (A.chart q q)
      let G := (F.nativeSharp r₀).metricAt 0 q
      let W := actualAxisRepack.symm ((1:ℝ),(C r₀ h₀).v q (A.chart q q))
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (c : ℝ)
    (temp : ∀ r∈J,
      0<graphActualClockSquare ((F.nativeSharp r).metricAt 0 p)
        (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c) (actualFillingNativeADMRead p y)) :
    ∀ r (R : r∈J),∀ t : ℝ,
      0<fderiv ℝ (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c)
        (actualAxisRepack.symm (t,y)) (actualAxisRepack.symm ((1:ℝ),(C r R).v p y)) := by
  let Z := actualFillingNativeADMRead p y
  let W (r : ℝ) := actualAxisRepack.symm ((1:ℝ),v r)
  let h := w∘(A.chart p).symm
  let θ := c30rTod5TrueComparisonClock h c
  let g (r : ℝ) := (F.nativeSharp r).metricAt 0 p
  let v₀ (r : ℝ) := chartB (g r) Z (W r) (W r)
  let a (r : ℝ) := fderiv ℝ θ Z (W r)
  have yZ : (actualAxisRepack Z).2=y := by
    simp only [Z,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have diff : DifferentiableAt ℝ h y :=
    ((WC p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp)
  have derivative (t : ℝ) (v : SpaceModel) :
      fderiv ℝ θ (actualAxisRepack.symm (t,y)) (actualAxisRepack.symm ((1:ℝ),v))=1-fderiv ℝ h y v := by
    have y' : (actualAxisRepack (actualAxisRepack.symm (t,y))).2=y := by
      simp only [ContinuousLinearEquiv.apply_symm_apply]
    have p := same_comparison_clock_true_derivative_at_any_height h c
      (actualAxisRepack.symm (t,y)) (actualAxisRepack.symm ((1:ℝ),v)) (y'.symm ▸ diff)
    simpa only [θ,ContinuousLinearEquiv.apply_symm_apply] using p
  have aRead (r : ℝ) : a r=1-fderiv ℝ h y (v r) := derivative 0 (v r)
  have aCont : ContinuousOn a J :=
    (continuousOn_const.sub ((fderiv ℝ h y).continuous.comp_continuousOn vC)).congr
      (fun r _=>aRead r)
  have gRead (r : ℝ) : g r Z=F.G r p y := F.nativeSharpReadsAllOriginalMetricSlots r 0 p y
  have Wneg (r : ℝ) (R : r∈J) : v₀ r<0 := by
    change chartB (g r) Z (W r) (W r)<0
    have A := (C r R).actualTimelike p y Y
    change chartB (g r) Z (actualAxisRepack.symm ((1:ℝ),(C r R).v p y))
      (actualAxisRepack.symm ((1:ℝ),(C r R).v p y))<0 at A
    simpa only [read r R,W] using A
  have nonzero (r : ℝ) (R : r∈J) : a r≠0 := by
    let B := graphActualClockGradient (g r) θ Z
    have d : IsUnit (g r Z).det := by rw [gRead]; exact isUnit_iff_ne_zero.mpr (F.negative r p y Y).ne
    have sym : (g r Z).transpose=g r Z := by rw [gRead]; exact F.symmetric r p y Y
    obtain ⟨I,Iread⟩ := Lor r R p y Y
    have eq (u v : SpaceTimeModel) : chartB (g r) Z u v=graphMinkowskiPair (I u) (I v) := by
      rw [←c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (g r) Z u v sym,gRead]
      exact Iread u v
    have tm : chartB (g r) Z B B<0 := by
      change chartB (g r) Z (graphActualClockGradient (g r) θ Z) (graphActualClockGradient (g r) θ Z)<0
      rw [actualGraph_clockSquare_same_metric (g r) θ Z d]
      exact neg_lt_zero.mpr (temp r R)
    have ψ : chartB (g r) Z (W r) B=a r := actualGraph_clockGradient_written (g r) θ Z d (W r)
    have no := c30rTod5_written_timelike_pair_does_not_vanish (I (W r)) (I B)
      (eq (W r) (W r) ▸ Wneg r R) (eq B B ▸ tm)
    exact fun e=>no ((eq (W r) B).symm.trans (ψ.trans e))
  have anchor : 0<a r₀ := by
    have O := c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph
      A F r₀ (C r₀ h₀) w WC P (Lor r₀ h₀) initial p y Y 1 ((C r₀ h₀).v p y)
    have Wp : chartB (g r₀) Z
        (actualAxisRepack.symm ((1:ℝ),(C r₀ h₀).v p y))
        (actualAxisRepack.symm ((1:ℝ),(C r₀ h₀).v p y))<0 :=
      (C r₀ h₀).actualTimelike p y Y
    rw [aRead,←read r₀ h₀]
    exact O Wp Wp
  have positive (r : ℝ) (R : r∈J) : 0<a r := by
    by_contra! neg
    obtain ⟨r',R',z⟩ := (Jc.image a aCont).Icc_subset
      (mem_image_of_mem a R) (mem_image_of_mem a h₀) ⟨neg,anchor.le⟩
    exact nonzero r' R' z
  intro r R t
  rw [derivative,read r R,←aRead]
  exact positive r R

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_late_reference_graph_clock_keeps_its_actual_future_sign_for_the_same_continuous_filled_columns

