import C30RTod5TheOriginalExtremeFixedAlphaChangeHasAnActualSmoothLocalInverseAndExactTimeAndRadiusAxesR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,A)
variable {M Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace Y][ChartedSpace A Y][IsManifold I₂ ∞ Y]

/-- The Killing field of the old extreme physical end is read through
the inverse of the same fixed-alpha rechart. Its exact written clock
component is unchanged. The angular legs have a compact uniform
bound because the inverse rechart, unlike the rescaled physical
Gaussian writer, is fixed independently of epsilon. -/
theorem c30rTod5_the_same_real_fixed_alpha_writer_reads_the_genuine_original_generator_with_same_small_clock_and_uniform_legs
    (T:∀x:M,TangentSpace STModel x)(X:ℝ→E→M)(L:ℝ→E→E)
    (a:OpenPartialHomeomorph Y A)(Φ:Y×ℝ→Y)(k:ℝ)
    (Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (K:Set E)(Kc:IsCompact K)(η C:ℝ)(C0:0≤C):
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ k
    let Ψi:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-k)
    let Lα:=fun ε z=>fderiv ℝ Ψi (Ψ z) (L ε (Ψ z))
    K⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k →
    (∀ε∈Ioo (0:ℝ) η,∀z∈K,MDifferentiableAt NativeSpaceTimeModel STModel (X ε) (Ψ z) ∧
      mfderiv NativeSpaceTimeModel STModel (X ε) (Ψ z) (L ε (Ψ z))=T (X ε (Ψ z)) ∧
      ‖L ε (Ψ z)‖≤C)→
    ∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
      mfderiv NativeSpaceTimeModel STModel (X ε∘Ψ) z (Lα ε z)=T (X ε (Ψ z)) ∧
      axisRead 0 (Lα ε z)=axisRead 0 (L ε (Ψ z)) ∧
      axisRead 1 (Lα ε z)=axisRead 1 (L ε (Ψ z)) ∧ ‖Lα ε z‖≤B:=by
  intro Ψ Ψi Lα hK hL
  let U:=c30rTod5OriginalFixedAlphaCoordinateRoom a Φ k
  let V:=c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-k)
  obtain ⟨Uo,Vo,sm,smi,inv,ax,bij⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ k Fs as bs zero add
  have axI:= (c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ (-k) Fs as bs zero add).2.2.2.2.2.1
  have diffU:ContDiffOn ℝ ∞ Ψ U:=sm
  have di:ContDiffOn ℝ ∞ (fderiv ℝ Ψi) V:=smi.fderiv_of_isOpen Vo (by simp)
  have im:MapsTo Ψ U V:=fun z hz=>(inv z hz).1
  have Cc:ContinuousOn (fun z=>‖fderiv ℝ Ψi (Ψ z)‖) K:=
    ((di.continuousOn.comp diffU.continuousOn im).norm).mono hK
  obtain ⟨m,mm⟩:=Kc.bddAbove_image Cc
  let B:=max 0 m*C
  refine ⟨B,mul_nonneg (le_max_left _ _) C0,?_⟩
  intro ε he z hz
  obtain ⟨xD,xL,xB⟩:=hL ε he z hz
  have zu:z∈U:=hK hz
  have zv:Ψ z∈V:=im zu
  have ψD:DifferentiableAt ℝ Ψ z:=(sm.contDiffAt (Uo.mem_nhds zu)).differentiableAt (by simp)
  have ψiD:DifferentiableAt ℝ Ψi (Ψ z):=(smi.contDiffAt (Vo.mem_nhds zv)).differentiableAt (by simp)
  let R:=fderiv ℝ Ψ z
  let Ri:=fderiv ℝ Ψi (Ψ z)
  have rid:Ri.comp R=ContinuousLinearMap.id ℝ E:=by
    have h:HasFDerivAt (Ψi∘Ψ) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq ((Uo.eventually_mem zu).mono (fun w hw=>(inv w hw).2))
    exact (ψiD.hasFDerivAt.comp z ψD.hasFDerivAt).unique h
  have back(v:E):R (Ri v)=v:=by
    obtain ⟨w,hw⟩:=(bij z zu).2 v
    rw [←hw]
    exact congrArg R (congrArg (fun r:E→L[ℝ]E=>r w) rid)
  have a(u:Ix4)(row:axisRead u∘Ψi=axisRead u):∀v:E,axisRead u (Ri v)=axisRead u v:=by
    have e:HasFDerivAt (axisRead u∘Ψi) ((axisRead u).comp Ri) (Ψ z):=
      (axisRead u).hasFDerivAt.comp (Ψ z) ψiD.hasFDerivAt
    rw [row] at e
    exact fun v=>congrArg (fun q:E→L[ℝ]ℝ=>q v) (e.unique (axisRead u).hasFDerivAt)
  have dr:HasMFDerivAt NativeSpaceTimeModel NativeSpaceTimeModel Ψ z R:=ψD.hasFDerivAt.hasMFDerivAt
  have dx:= (xD.hasMFDerivAt.comp z dr).mfderiv
  refine ⟨?_,a 0 (funext (fun v=>(axI v).1)) _,a 1 (funext (fun v=>(axI v).2)) _,?_⟩
  · rw [dx]
    change mfderiv NativeSpaceTimeModel STModel (X ε) (Ψ z) (R (Ri (L ε (Ψ z))))=_
    rw [back]
    exact xL
  · have h:‖Ri‖≤max 0 m:=(mm (mem_image_of_mem _ hz)).trans (le_max_right _ _)
    exact (Ri.le_opNorm (L ε (Ψ z))).trans (mul_le_mul h xB (norm_nonneg _) (le_max_left _ _))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_real_fixed_alpha_writer_reads_the_genuine_original_generator_with_same_small_clock_and_uniform_legs
