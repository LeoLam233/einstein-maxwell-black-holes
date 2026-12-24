import C30RTod5OneOriginalPhysicalZoomReadsAllActualLateExtremeRoofsOnTheirBufferedUncutDepthWindowsAndTheirSameGaussianEvents
import C30RTod5TheSameTrueFixedAlphaExtremeHeightIsSmoothInItsOriginalNativeWindowAndRegistersTheActualUncutGraphEventThroughoutThatWindowR4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The true entire fixed-alpha spacetime receiver (not merely its
chosen graph) is its parent product in its original physical
time units. Thus the native maximal equation can be moved into
this room without postulating another coordinate inverse or another
lift for the same retained physical graph. -/
theorem c30rTod5_the_true_unmodified_extreme_fixed_alpha_ambient_writer_already_has_its_exact_original_product_clock_and_smooth_orbit_on_the_whole_open_room
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
    (b l σ η:ℝ)(ε:ℝ)(ep:0<ε)(ss:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (tar:e.target=Ioi b×ˢ(univ:Set C))
    (i:C)(as:ContMDiffOn I₂ I₂ ∞ (chartAt Ω i).symm (chartAt Ω i).target)
    (φS:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (pS:ContMDiff I₃ I₂ ∞ (fun q:ℝ×C=>P.eval q.1 q.2)):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let a:=chartAt Ω i
    let F:=c30rTod5CanonicalTravelSlots
    let r:=fun z:E=>ε*(F z).2.1
    let t:=fun z:E=>(F z).1/ε
    let dep:=fun z:E=>-Real.log (r z)
    let α:=fun z:E=>a.symm (F z).2.2
    let β:=fun z:E=>Φ (α z,-((F z).2.1*(F z).1))
    let y:=fun z:E=>P.eval (-(t z)) (β z)
    let q:=fun z:E=>e.symm (dep z,y z)
    let time:=fun z=>σ*t z
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let X:=originalChargedScaledCorotatingEvent J i Γ Φ ε∘Ψ
    ContMDiffOn I₃ CutModel ∞ e.symm e.target→
    ∀z:E,z∈c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)→
      0<r z→max b l<dep z→Γ (y z)*r z∈Ioo (0:ℝ) η→
      q z∈e.source ∧ e (q z)=(dep z,y z) ∧
      ContDiffAt ℝ ∞ time z ∧ ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧
      X z=(N.product (time z,q z)).val:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a F r t dep α β y q time Ψ X inv z inRoom rz dz material
  have βz:β z∈a.source:=by simpa only [β,α,neg_one_mul] using inRoom.2
  have az:(F z).2.2∈a.target:=inRoom.1
  have pos:(dep z,y z)∈e.target:=by
    rw [tar]
    exact ⟨(le_max_left _ _).trans_lt dz,mem_univ _⟩
  have sc:ContDiff ℝ ∞ (fun z:E=>(F z).2.1):=contDiff_fst.comp (contDiff_snd.comp F.contDiff)
  have tc:ContDiff ℝ ∞ (fun z:E=>(F z).1):=contDiff_fst.comp F.contDiff
  have ζc:ContDiff ℝ ∞ (fun z:E=>(F z).2.2):=contDiff_snd.comp (contDiff_snd.comp F.contDiff)
  have ts:ContDiff ℝ ∞ t:=tc.div_const _
  have ds:ContDiffAt ℝ ∞ dep z:=((contDiff_const.mul sc).contDiffAt.log rz.ne').neg
  have aa:ContMDiffAt NativeSpaceTimeModel I₂ ∞ α z:=
    (as.contMDiffAt (a.open_target.mem_nhds az)).comp z (contMDiffAt_iff_contDiffAt.mpr ζc.contDiffAt)
  have br:ContMDiffAt NativeSpaceTimeModel RModel ∞ (fun w:E=>-((F w).2.1*(F w).1)) z:=
    contMDiffAt_iff_contDiffAt.mpr ((sc.mul tc).neg.contDiffAt)
  have bs:ContMDiffAt NativeSpaceTimeModel I₂ ∞ β z:=φS.contMDiffAt.comp z (aa.prodMk br)
  have ys:ContMDiffAt NativeSpaceTimeModel I₂ ∞ y z:=
    pS.contMDiffAt.comp z ((contMDiffAt_iff_contDiffAt.mpr ts.neg.contDiffAt).prodMk bs)
  have qs:ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z:=
    (inv.contMDiffAt (e.open_target.mem_nhds pos)).comp z ((contMDiffAt_iff_contDiffAt.mpr ds).prodMk ys)
  refine ⟨e.map_target pos,e.right_inv pos,(contDiff_const.mul ts).contDiffAt,qs,?_⟩
  have cancel:P.eval (σ*time z) (y z)=β z:=by
    have p:σ*time z=t z:=by dsimp only [time];rw [←mul_assoc,←pow_two,ss,one_mul]
    rw [p]
    change P.eval (t z) (P.eval (-(t z)) (β z))=_
    rw [←P.add,add_neg_cancel,P.zero]
  have col:σ*ε*time z=(F z).1:=by
    change σ*ε*(σ*((F z).1/ε))=(F z).1
    calc
      _=σ^2*(ε*((F z).1/ε)):=by ring
      _=(F z).1:=by
        rw [ss,one_mul,mul_comm ε]
        exact div_mul_cancel₀ _ ep.ne'
  have rd:0<ε*(F z).2.1:=rz
  have eq:=c30rTod5_the_actual_extreme_end_clock_reads_the_same_original_scaled_spacetime_at_every_real_time
    N e J Γ Φ P σ l η invP invΦ comm flight event i ε (F z).2.1 rd (time z) (y z)
    (cancel.symm ▸ βz) ((le_max_right _ _).trans_lt dz) material
  change (N.product (time z,q z)).val=originalChargedScaledCorotatingEvent J i Γ Φ ε
      (F.symm (σ*ε*time z,(F z).2.1,a (P.eval (σ*time z) (y z)))) at eq
  rw [col,cancel] at eq
  change originalChargedScaledCorotatingEvent J i Γ Φ ε (F.symm ((F z).1,(F z).2.1,a (Φ (α z,(-1:ℝ)*((F z).2.1*(F z).1)))))=_
  rw [neg_one_mul]
  exact eq.symm
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_unmodified_extreme_fixed_alpha_ambient_writer_already_has_its_exact_original_product_clock_and_smooth_orbit_on_the_whole_open_room
