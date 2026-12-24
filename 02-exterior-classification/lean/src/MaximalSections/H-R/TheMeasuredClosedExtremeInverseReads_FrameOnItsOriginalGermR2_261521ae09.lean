import C30RTod5TheSameTwoPhysicalExtremeShouldersAndBothStrictlyRetainedPagesSupplyTheWholeSolvedHeightOnOneOriginalFixedRimR2

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds
open Tod3.StationaryTransform Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ} [Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)] {T:Type*}
local notation "Q" => C30RBase H

/-- The power on the actual closed shoulder is measured at the real
center and the same open germ. The radius used by the maximum principle
is read from that log chart, not from a separate glued coordinate. -/
theorem c30rTod5_the_actual_closed_switch_inverse_supplies_the_original_nonpure_power_frame_on_its_same_physical_log_germ
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
    {c:I→ℝ}{e:∀i,OpenPartialHomeomorph Q (ℝ×Y i)}{φ:I→ℝ→ℝ}
    {X:C30RTod5SamePhysicalCutRadius e c φ}{L:(ℝ×Ω)≃L[ℝ]SpaceModel}
    {A:ActualFillingOriginalInteriorAndTerminalCharts
       (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q T Ω}
    {R:C30RTod5ActualSameTruncationShellRoster A L I}{band:Set ℝ}
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
    (old:Bool×Q)(terminal:T)(i:I)(s:ℝ)
    (point:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)))
    (k:C30RTod5SignedFillIndex H T)(G:Cov2)(f:E→E)(z:E)(ε σ m:ℝ)
    (ep:0<ε)(mp:0<m)(rp:0<z 1)(sig:σ^2=1):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let B:=W.actualWholePhysicalFill old terminal
    point∈(C.chart k).source→
    actualAxisRepack (f z)=(0,C.chart k point)→
    IsUnit (actualChartJacobian f z).det→
    (∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ f O)→
    (G=ᶠ[𝓝 z]fun w=>(actualChartJacobian f w).transpose*B.actualTensor s k (actualAxisRepack (f w)).2*actualChartJacobian f w)→
    (∀w:E,(actualAxisRepack (f w)).1=σ*(w 0)/ε)→
    (∀ᶠ w in 𝓝 z,((e i) ((C.chart k).symm (actualAxisRepack (f w)).2).val.2.val).1=-Real.log (ε*w 1))→
    ActualMaterialPowerSignsAt G ε 1 (1/2) m true z→
    C30RTod5ActualExtremeNonpureEndPowerFrame (X:=X) W old terminal i s point:=by
  intro C B source cent det smooth model time log paid
  have sg:σ=1∨σ=-1:=by
    have h:(σ-1)*(σ+1)=0:=by nlinarith [sig]
    rcases mul_eq_zero.mp h with p|p
    · left; linarith
    · right; linarith
  have atZ:(actualAxisRepack (f z)).2=C.chart k point:=congrArg Prod.snd cent
  have fp:f z=actualAxisRepack.symm (0,C.chart k point):=
    actualAxisRepack.injective (cent.trans (actualAxisRepack.apply_symm_apply _).symm)
  have place:(C.chart k).symm (actualAxisRepack (f z)).2=point:=by
    rw [atZ]
    exact (C.chart k).left_inv source
  have near:∀ᶠ w:E in 𝓝 z,0<w 1:=by
    change ∀ᶠ w:E in 𝓝 z,axisRead 1 w∈Ioi (0:ℝ)
    exact (axisRead 1).continuous.continuousAt.eventually (Ioi_mem_nhds (show 0<axisRead 1 z from rp))
  have eq:∀ᶠ w in 𝓝 z,(ε*σ)*(f w) 0=w 0+0 ∧
      Real.exp (-((e i) ((C.chart k).symm (actualAxisRepack (f w)).2).val.2.val).1)=ε*w 1:=by
    filter_upwards [near,log] with w wp read
    refine ⟨?_,?_⟩
    · change (ε*σ)*(actualAxisRepack (f w)).1=w 0+0
      rw [time w,add_zero]
      calc
        _=σ^2*(w 0*(ε/ε)):=by ring
        _=w 0:=by rw [sig,div_self ep.ne',mul_one,one_mul]
    · rw [read,neg_neg,Real.exp_log (mul_pos ep wp)]
  have center:=eq.self_of_nhds.2
  rw [place] at center
  exact ⟨k,G,f,z,ε,σ,m,ep,mp,rp,sg,center.symm,source,fp,det,smooth,model,eq,paid⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_closed_switch_inverse_supplies_the_original_nonpure_power_frame_on_its_same_physical_log_germ
