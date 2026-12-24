import C30RSeatEndsEveryAttainedPartOfTheOriginalPartlyMissingComponentUsesTheSameSmoothPhysicalCornerChartAsItsActualCompletedGaussianFieldsR5
import C30RSeatEndsOnePhysicalTangentAndJointContinuityAreRetainedWhenTheRealNormalClockIsReadThroughItsTrueOpenChart
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M]
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => (ℝ×(ℝ×Ω))
local notation "X" => SpaceTimeModel

/-- Reading the positive half of a fixed physical chart suffices to recover
the full derivative of a regular subcurve at its endpoint. No identity of charts
on an arbitrary nonphysical negative continuation is assumed. -/
private theorem genuine_right_ray_reads_the_original_column
    (i:X→M)(p:X)(u:X)(m:M)(v:TVec m)(ip:i p=m)
    (md:MDifferentiableAt NativeSpaceTimeModel STModel i p)
    (ray:ℝ→M)(r0:ray 0=m)(jet:HasDerivAt ((extChartAt STModel m)∘ray) (chartForward m m v) 0)
    (pos:∀ᶠ t in 𝓝[>] (0:ℝ),i (t • u+p)=ray t):
    mfderiv NativeSpaceTimeModel STModel i p u=v:=by
  let A:=fun t:ℝ=>t • u+p
  let C:=i∘A
  let e:=extChartAt STModel m
  have a0:A 0=p:=by simp [A]
  have c0:C 0=m:=(congrArg i a0).trans ip
  have lin:HasDerivAt A u 0:=by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).add_const p
  have dm:MDifferentiableAt RModel NativeSpaceTimeModel A 0:=mdifferentiableAt_iff_differentiableAt.mpr lin.differentiableAt
  have im:MDifferentiableAt NativeSpaceTimeModel STModel i (A 0):=a0.symm ▸ md
  have cm:MDifferentiableAt RModel STModel C 0:=im.comp 0 dm
  have mem:C 0∈e.source:=c0.symm ▸ mem_extChartAt_source m
  have inside:∀ᶠ t in 𝓝 (0:ℝ),C t∈e.source:=cm.continuousAt.tendsto.eventually ((isOpen_extChartAt_source m).mem_nhds mem)
  have em:ContMDiffAt STModel STModel ∞ e (C 0):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using mem)
  have df:DifferentiableAt ℝ (e∘C) 0:=mdifferentiableAt_iff_differentiableAt.mp ((em.mdifferentiableAt (by decide)).comp 0 cm)
  have eq:(e∘C)=ᶠ[𝓝[>] (0:ℝ)](e∘ray):=pos.mono (fun t h=>congrArg e h)
  have b0:(e∘C) 0=(e∘ray) 0:=congrArg e (c0.trans r0.symm)
  have part:HasDerivWithinAt (e∘C) (chartForward m m v) (Ioi (0:ℝ)) 0:=
    jet.hasDerivWithinAt.congr_of_eventuallyEq eq b0
  have slope:deriv (e∘C) 0=chartForward m m v:=
    (df.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans (part.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have result:HasDerivAt (e∘C) (chartForward m m v) 0:=slope ▸ df.hasDerivAt
  have actual:=(an_actual_spacetime_curve_in_one_open_written_clock_room_has_the_same_original_velocity_as_read_back_from_its_written_derivative m C 0 (chartForward m m v) inside result).2
  rw [c0] at actual
  have vtrue:(mfderiv RModel STModel C 0) (1:ℝ)=v:=actual.trans (chartBackward_forward m m (mem_extChartAt_source m) v)
  have chain:=mfderiv_comp_apply 0 im dm (1:ℝ)
  have slopeA : (mfderiv RModel NativeSpaceTimeModel A 0 (1:ℝ):X)=u:=by
    rw [mfderiv_eq_fderiv];exact lin.deriv
  let leg:=fun p v:X=>(mfderiv NativeSpaceTimeModel STModel i p v:SpaceTimeModel)
  have ch : (mfderiv RModel STModel C 0 (1:ℝ):SpaceTimeModel)=leg (A 0) (mfderiv RModel NativeSpaceTimeModel A 0 (1:ℝ)):=chain
  have close : leg (A 0) (mfderiv RModel NativeSpaceTimeModel A 0 (1:ℝ))=leg p u:=congrArg₂ leg a0 slopeA
  have whole : leg p u=v:=(ch.trans close).symm.trans vtrue
  exact whole

/-- For ANY signed writer retained by the actual logarithmic completion, its
outward column is computed at the same old parametrized ray. All negative-side
chart choices disappear; the velocity includes the very same exponential clock. -/
theorem the_first_normal_of_the_genuine_signed_material_writer_is_the_actual_normalized_affine_velocity_at_the_original_attained_point
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (J:ℝ→ℝ×C→M)(κ w A₀:ℝ)(kp:0<κ)(y:C)(m:M)(j:Z→M)
    (own:ActualPhysicalOverlapWrittenBy J κ y m j)(L:M×SpaceTimeModel)
    (atOrigin:-A₀∈H.originalCenteredAffineDomain L)(foot:(H.originalCenteredAffinePhase L (-A₀)).1=m)
    (zeroRad:∀s:ℝ,J 0 (s,y)=(H.originalCenteredAffinePhase L (Real.exp (κ*s-w)-A₀)).1):
    let c:=chartAt Ω y;let b:=c y;let p:=b.1 • eAxis 2+b.2 • eAxis 3
    let η:=fun z:X=>(z 1,z 0,z 2,z 3);let i:=j∘η
    mfderiv NativeSpaceTimeModel STModel i p (eAxis 0)=
      Real.exp (-w) • (H.originalCenteredAffinePhase L (-A₀)).2:=by
  classical
  intro c b p η i
  let d₀:=Real.exp (-w)
  let q:=fun t:ℝ=>phaseScale d₀ (H.originalCenteredAffinePhase L (d₀*t-A₀))
  let ray:=fun t:ℝ=>(q t).1
  have p0:η p=((0:ℝ),0,b):=by ext <;> simp [η,p,eAxis]
  obtain ⟨jm,⟨V,vo,atV,reg,read⟩,_⟩:=own
  have ip:i p=m:=(congrArg j p0).trans jm
  have hη:ContDiff ℝ ∞ η:=by dsimp [η];fun_prop
  have mdη:ContMDiffAt NativeSpaceTimeModel 𝓘(ℝ,Z) ∞ η p:=contMDiffAt_iff_contDiffAt.mpr hη.contDiffAt
  have vp:η p∈V:=p0.symm ▸ atV
  have im:MDifferentiableAt NativeSpaceTimeModel STModel i p:=((reg (η p) vp).2.comp p mdη).mdifferentiableAt (by decide)
  have q0:(q 0).1=m:=by simpa only [q,phaseScale,mul_zero,zero_sub] using foot
  obtain ⟨_,_,_,_,geo⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity L
  have hg:H.GeoAt (H.originalCenteredAffinePhase L) (d₀*0+ -A₀):=geo _ (by simpa using atOrigin)
  have shifted:H.GeoAt (fun t=>(H.originalCenteredAffinePhase L) (t+ -A₀)) (d₀*0):=hg.shift
  have gr:H.GeoAt q 0:=by
    simpa only [q,sub_eq_add_neg] using
      (shifted.affine_scale:H.GeoAt (fun t=>phaseScale d₀ ((H.originalCenteredAffinePhase L) (d₀*t+ -A₀))) 0)
  have inChart:(q 0).1∈(extChartAt STModel m).source:=q0.symm ▸ mem_extChartAt_source m
  have jet:HasDerivAt ((extChartAt STModel m)∘ray) (chartForward m m (q 0).2) 0:=by
    have h:HasDerivAt ((extChartAt STModel m)∘ray) (chartForward m (q 0).1 (q 0).2) 0:=(gr.read m inChart).fst
    rwa [q0] at h
  have rayChart(t:ℝ):η (t • eAxis 0+p)=(0,t,b):=by ext <;> simp [η,p,eAxis]
  have h0:ContinuousAt (fun t:ℝ=>(0,t,b):ℝ→Z) 0:=by fun_prop
  have near:∀ᶠ t in 𝓝 (0:ℝ),(0,t,b)∈V:=h0.tendsto.eventually (vo.mem_nhds atV)
  have yc:c.symm b=y:=c.left_inv (mem_chart_source Ω y)
  have ow:∀ᶠ t in 𝓝[>] (0:ℝ),i (t • eAxis 0+p)=ray t:=by
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>] 0)] with t tv tp
    have r:=read (0,t,b) tv tp
    have mul:κ*(Real.log t/κ)=Real.log t:=by field_simp [kp.ne']
    have val:Real.exp (κ*(Real.log t/κ)-w)=d₀*t:=by
      rw [mul,sub_eq_add_neg,Real.exp_add,Real.exp_log tp,mul_comm]
    change j (η (t • eAxis 0+p))=ray t
    rw [rayChart]
    change j (0,t,b)=J (κ*t*0/2) (Real.log t/κ,c.symm b) at r
    rw [mul_zero,zero_div,yc] at r
    exact r.trans ((zeroRad _).trans (congrArg (fun s:ℝ=>(H.originalCenteredAffinePhase L (s-A₀)).1) val))
  have col:=genuine_right_ray_reads_the_original_column i p (eAxis 0) m (q 0).2 ip im ray q0 jet ow
  simpa only [q,phaseScale,mul_zero,zero_sub] using col
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_first_normal_of_the_genuine_signed_material_writer_is_the_actual_normalized_affine_velocity_at_the_original_attained_point
