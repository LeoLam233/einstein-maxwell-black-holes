import C30RSeatEndsTheSmoothAngularMotionInAnArbitraryContinuousReceivingChartOfBothRindlerAxesIsAlreadyReadOnOneTruePositiveOrbitBeforeTakingAnyDerivativeAtThePossiblyMissingCornerR2
import C30RTod5TheActualClockZeroRimCarriesTheOldOriginalMetricAsASmoothPositiveBilinearFormInItsOwnPhysicalChartsR8

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace C][ChartedSpace Ω C]

/-- The fixed original clock-zero sheet lies entirely on the physical
positive side. Its own angular writer and true angular inverse identify
the Rindler receiving angle smoothly in both directions. This argument
does not evaluate either physical map at a possibly missing corner. -/
theorem c30rTod5_one_real_positive_rindler_germ_reads_both_native_smooth_angular_directions_of_the_same_terminal_packet
    (e:OpenPartialHomeomorph C Ω)(y:C)(ys:y∈e.source)
    (X:E→M)(J:C→M)(B:M→C)(a b:ℝ)
    (reg:PhysicalRegularAt X (originalErnstAngularCoordinateLift a b (e y)))
    (js:ContMDiffAt PC STModel ∞ J y)(bs:ContMDiffAt STModel PC ∞ B (J y))
    (writer:∀ᶠ x in 𝓝 y,X (originalErnstAngularCoordinateLift a b (e x))=J x)
    (reader:∀ᶠ x in 𝓝 y,B (J x)=x):
    ContMDiffAt PC PC ∞ e y ∧ ContMDiffAt PC PC ∞ e.symm (e y):=by
  let L:Ω→E:=originalErnstAngularCoordinateLift a b
  let β:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
  let z:=L (e y)
  have βL (w:Ω):β (L w)=w:=by
    change (axisRead 2 (L w),axisRead 3 (L w))=w
    simp [L,originalErnstAngularCoordinateLift,axisRead,eAxis]
  have ls:ContDiff ℝ ∞ L:=
    ((contDiff_const.add ((contDiff_fst : ContDiff ℝ ∞ (Prod.fst:Ω→ℝ)).smul contDiff_const)).add
      ((contDiff_snd : ContDiff ℝ ∞ (Prod.snd:Ω→ℝ)).smul contDiff_const))
  obtain ⟨f,zs,same,ws,rs⟩:=
    a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source X z reg
  have at₀:X z=J y:=writer.self_of_nhds
  have rs₀:ContMDiffAt STModel STModel ∞ f.symm (J y):=by rw [←at₀];exact rs
  have βs:ContMDiff STModel PC ∞ (β:E→Ω):=contMDiff_iff_contDiff.mpr β.contDiff
  have forward:ContMDiffAt PC PC ∞ (fun x=>β (f.symm (J x))) y:=
    βs.contMDiffAt.comp y (rs₀.comp y js)
  have near:Tendsto (L∘(e:C→Ω)) (𝓝 y) (𝓝 z):=
    (ls.continuous.continuousAt.comp (e.continuousAt ys)).tendsto
  have good:(fun x=>β (f.symm (J x)))=ᶠ[𝓝 y](e:C→Ω):=by
    filter_upwards [writer,near.eventually same,near.eventually (f.open_source.eventually_mem zs)] with x h m live
    have XX:f.symm (J x)=L (e x):=(congrArg f.symm h.symm).trans
      ((congrArg f.symm m).trans (f.left_inv live))
    rw [XX,βL]
  refine ⟨forward.congr_of_eventuallyEq good.symm,?_⟩
  have yt:e y∈e.target:=e.map_source ys
  have trans:Tendsto (e.symm:Ω→C) (𝓝 (e y)) (𝓝 y):=by
    simpa only [e.left_inv ys] using (e.continuousAt_symm yt).tendsto
  have ins:(X∘ L) (e y)=J y:=at₀
  have ls₀:ContMDiffAt PC STModel ∞ L (e y):=
    contMDiffAt_iff_contDiffAt.mpr ls.contDiffAt
  have fsL:ContMDiffAt PC STModel ∞ (X∘ L) (e y):=
    ContMDiffAt.comp (I:=PC) (I':=STModel) (I'':=STModel) (e y) ws ls₀
  have bsL:ContMDiffAt STModel PC ∞ B ((X∘ L) (e y)):=by rw [ins]; exact bs
  have readS:ContMDiffAt PC PC ∞ (B ∘ (X ∘ L)) (e y):=
    ContMDiffAt.comp (I:=PC) (I':=STModel) (I'':=PC) (e y) bsL fsL
  have qr:(B∘X∘ L:Ω→C)=ᶠ[𝓝 (e y)](e.symm:Ω→C):=by
    filter_upwards [trans.eventually writer,trans.eventually reader,e.open_target.eventually_mem yt] with u W R U
    change B (X (L u))=e.symm u
    rw [show X (L u)=J (e.symm u) from (congrArg (fun a:Ω=>X (L a)) (e.right_inv U)).symm.trans W]
    exact R
  exact readS.congr_of_eventuallyEq qr.symm
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_real_positive_rindler_germ_reads_both_native_smooth_angular_directions_of_the_same_terminal_packet
