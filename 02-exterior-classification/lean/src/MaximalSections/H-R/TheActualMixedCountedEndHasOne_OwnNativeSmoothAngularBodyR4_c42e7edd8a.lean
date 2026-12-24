import C30RTod5EveryRindlerReceivingAngleIsActuallySmoothInTheExactRegisteredClockZeroSectionOfItsOwnCountedEnd
import C30RTod5TheTrueMixedRindlerMetricAtTheRealOrCompletedAxisSuppliesItsSmoothSymmetricPositiveMaterialScreenR2
import C30RTod5OneActualTerminalAngularTensorAndBothGeneratedDriftsKeepEveryLiteralPhysicalFillingChartR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
abbrev MixedIntrinsicAngularGram (C:Type*):=C→Ω→L[ℝ]Ω→L[ℝ]ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

/-- The actual light-axis screen (or its unique one-sided physical limit
in a missing-corner room) descends to one positive tensor in the original
angular manifold. The four-dimensional argument for overlap compatibility
is detected on the literal positive orbit, prior to taking any zero limit. -/
theorem c30rTod5_the_same_mixed_counted_rim_owns_its_intrinsic_smooth_positive_angular_metric_in_every_genuine_filling_chart
    {C K:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C][TopologicalSpace K]
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:OpenPartialHomeomorph Q (ℝ×C))(low l:ℝ)(low_le:low≤l)
    (target:e.target=Ioi low×ˢ(univ:Set C))
    (smooth:letI:=H.actualOrbitChartedSpace
      ContMDiffOn CutModel (RModel.prod PC) ∞ e e.source ∧
      ContMDiffOn (RModel.prod PC) CutModel ∞ e.symm e.target)
    (mark:C≃ₜK)(G:Ω×K→M)(κ:ℝ)
    (A:(i:K)→OriginalCountedPhysicalRindlerPatch H G κ i)
    (event:∀s>l,∀y:C,(N.product (0,e.symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y)):
    let θ(i:C):=c30rTod5RindlerOnTheSameOriginalAngle mark (A (mark i)).θ
    ∃γ:MixedIntrinsicAngularGram C,
      (∀y,(∀u v,γ y u v=γ y v u)∧∀u,u≠0→0<γ y u u) ∧
      (∀i y,mark y∈(A (mark i)).near→
        γ y=(c30rTod5GenuineMixedLimitingAngularGram (A (mark i)).g (θ i y)).bilinearComp
          (mfderiv PC PC (θ i) y) (mfderiv PC PC (θ i) y)) ∧
      ∀ (e':OpenPartialHomeomorph C Ω),
        ContMDiffOn PC PC ∞ e' e'.source→ContMDiffOn PC PC ∞ e'.symm e'.target→
        ContDiffOn ℝ ∞ (c30rTod5LiteralAngularGramWrittenIn γ e') e'.target:=by
  intro θ
  let U(i:C):Set C:=mark ⁻¹' (A (mark i)).near
  let go(i:C):Set Ω:=(θ i).symm ⁻¹' U i ∩ (θ i).target
  let read(i:C):Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ:=c30rTod5GenuineMixedLimitingAngularGram (A (mark i)).g
  let leg(i y:C):Ω→L[ℝ]Ω:=mfderiv PC PC (θ i) y
  let γ(y:C):Ω→L[ℝ]Ω→L[ℝ]ℝ:=(read y (θ y y)).bilinearComp (leg y y) (leg y y)
  have Uo(i:C):IsOpen (U i):=(A (mark i)).open_near.preimage mark.continuous
  have self(i:C):i∈U i:=(A (mark i)).center
  have reads(i:C):U i⊆(θ i).source ∧ ContMDiffOn PC PC ∞ (θ i) (U i) ∧
      ContMDiffOn PC PC ∞ (θ i).symm (go i):=
    c30rTod5_the_real_clock_zero_registration_makes_each_mixed_rindler_receiving_angle_smooth_at_every_label_it_reads
      N e low l low_le target smooth mark G κ (A (mark i)) event
  have Go(i:C):IsOpen (go i):=by
    rw [show go i=(θ i).target ∩ (θ i).symm ⁻¹' U i from inter_comm ((θ i).symm ⁻¹' U i) ((θ i).target)]
    exact (θ i).continuousOn_symm.isOpen_inter_preimage (θ i).open_target (Uo i)
  have into(i y:C)(hy:y∈U i):θ i y∈go i:=
     by
      refine ⟨?_,(θ i).map_source ((reads i).1 hy)⟩
      change (θ i).symm (θ i y)∈U i
      exact Eq.mpr (congrArg (fun w=>w∈U i) ((θ i).left_inv ((reads i).1 hy))) hy
  have fwd(i y:C)(hy:y∈U i):ContMDiffAt PC PC ∞ (θ i) y:=
    (reads i).2.1.contMDiffAt ((Uo i).mem_nhds hy)
  have inv(i y:C)(hy:y∈U i):ContMDiffAt PC PC ∞ (θ i).symm (θ i y):=
    (reads i).2.2.contMDiffAt ((Go i).mem_nhds (into i y hy))
  have lifts(i y:C)(hy:y∈U i):
    c30rTod5GenuineMixedAngularInjection (θ i y) ∈ ((A (mark i)).O:Set E):=by
    have e : c30rTod5GenuineMixedAngularInjection (θ i y)=c30rTod5LiftArmScreen ((A (mark i)).θ (mark y)):=rfl
    have p: c30rTod5LiftArmScreen ((A (mark i)).θ (mark y))∈(A (mark i)).U:=(A (mark i)).foot _ hy
    exact e.symm ▸ (A (mark i)).in_chart p
  have localProps(i:C):=
    c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H G κ (A (mark i))
  have localSmooth(i y:C)(hy:y∈U i):ContDiffAt ℝ ∞ (read i) (θ i y):=
    (localProps i).1.contDiffAt
      (((A (mark i)).O.isOpen.preimage c30rTod5GenuineMixedAngularInjection.continuous).mem_nhds (lifts i y hy))
  have invLeg(i y:C)(hy:y∈U i)(u:Ω):
      mfderiv PC PC (θ i).symm (θ i y) (leg i y u)=u:=by
    have h:((θ i).symm:Ω→C) ∘ (θ i:C→Ω)=ᶠ[𝓝 y] id:=
      ((Uo i).eventually_mem hy).mono (fun a A=> (θ i).left_inv ((reads i).1 A))
    have c:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) y
       ((inv i y hy).mdifferentiableAt (by simp)) ((fwd i y hy).mdifferentiableAt (by simp)) u
    have e:(mfderiv PC PC ((θ i).symm ∘ θ i:C→C) y : Ω→L[ℝ]Ω)=
        mfderiv PC PC (id:C→C) y:=h.mfderiv_eq (I:=PC) (I':=PC)
    have e':(mfderiv PC PC (id:C→C) y : Ω→L[ℝ]Ω)=
        ContinuousLinearMap.id ℝ Ω:=by rw [mfderiv_id];rfl
    have eval:(mfderiv PC PC ((θ i).symm ∘ θ i:C→C) y : Ω→L[ℝ]Ω) u=u:=
      congrArg (fun f:Ω→L[ℝ]Ω=>f u) (e.trans e')
    exact c.symm.trans eval
  have written(i y:C)(hy:y∈U i):
      γ y=(read i (θ i y)).bilinearComp (leg i y) (leg i y):=by
    let ab:Ω→Ω:=θ i ∘ (θ y).symm
    have eq:ab=((A (mark i)).θ ∘ (A (mark y)).θ.symm:Ω→Ω):=by
      funext z
      change (A (mark i)).θ (mark (mark.symm ((A (mark y)).θ.symm z)))=_
      rw [mark.apply_symm_apply]
      rfl
    have atY:(θ y).symm (θ y y)=y:=(θ y).left_inv ((reads y).1 (self y))
    have abS:ContMDiffAt PC PC ∞ ab (θ y y):=
      ContMDiffAt.comp (I:=PC) (I':=PC) (I'':=PC) (θ y y)
        (atY.symm ▸ fwd i y hy) (inv y y (self y))
    have abD:DifferentiableAt ℝ ab (θ y y):=(abS.mdifferentiableAt (by simp)).differentiableAt
    have EqLoc:ab ∘ θ y=ᶠ[𝓝 y] (θ i: C→Ω):=
      ((Uo y).eventually_mem (self y)).mono (fun z Z=>congrArg (θ i) ((θ y).left_inv ((reads y).1 Z)))
    have chain(u:Ω):fderiv ℝ ab (θ y y) (leg y y u)=leg i y u:=by
      have c:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) y
        (abS.mdifferentiableAt (by simp)) ((fwd y y (self y)).mdifferentiableAt (by simp)) u
      rw [EqLoc.mfderiv_eq,mfderiv_eq_fderiv] at c
      exact c.symm
    have raw(u v:Ω):read i (θ i y) (fderiv ℝ ab (θ y y) u) (fderiv ℝ ab (θ y y) v)=read y (θ y y) u v:=by
      rw [eq]
      exact c30rTod5_two_actual_mixed_rindler_charts_have_the_same_intrinsic_angular_gram_at_each_actual_shared_label
        H G κ (A (mark y)) (A (mark i)) (mark y) (self y) hy (eq ▸ abD) u v
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change read y (θ y y) (leg y y u) (leg y y v)=read i (θ i y) (leg i y u) (leg i y v)
    simpa only [chain] using (raw (leg y y u) (leg y y v)).symm
  refine ⟨γ,?_,written,?_⟩
  · intro y
    refine ⟨(fun u v=>(localProps y).2.1 (mark y) (self y) (leg y y u) (leg y y v)),?_⟩
    intro u hn
    have un:leg y y u≠0:=by
      intro z
      have p:=invLeg y y (self y) u
      rw [z] at p
      exact hn (p.symm.trans (map_zero (mfderiv PC PC (θ y).symm (θ y y))))
    exact (localProps y).2.2 _ un
  · intro c cs ci
    let X:=c30rTod5LiteralAngularGramWrittenIn γ c
    have slot (u v:Ω):ContDiffOn ℝ ∞ (fun z=>X z u v) c.target:=by
      intro z Z
      let y:=c.symm z
      let B:=c.target ∩ c.symm ⁻¹' U y
      let σ:Ω→Ω:=θ y ∘ c.symm
      have Bz:z∈B:=⟨Z,self y⟩
      have Bo:IsOpen B:=c.continuousOn_symm.isOpen_inter_preimage c.open_target (Uo y)
      have ss:ContMDiffOn PC PC ∞ σ B:=(reads y).2.1.comp (ci.mono inter_subset_left) (fun _ h=>h.2)
      have f:ContDiffOn ℝ ∞ σ B:=contMDiffOn_iff_contDiffOn.mp ss
      have d:ContDiffOn ℝ ∞ (fderiv ℝ σ) B:=f.fderiv_of_isOpen Bo (m:=∞) (by simp)
      have g:ContDiffOn ℝ ∞ (read y ∘ σ) B:=fun w W=>
        ((localSmooth y (c.symm w) W.2).comp w ((f.contDiffAt (Bo.mem_nhds W)))).contDiffWithinAt
      let R:Ω→ℝ:=fun w=>read y (σ w) (fderiv ℝ σ w u) (fderiv ℝ σ w v)
      have Rs:ContDiffOn ℝ ∞ R B:=(g.clm_apply (d.clm_apply contDiffOn_const)).clm_apply (d.clm_apply contDiffOn_const)
      have pair: (fun p=>X p u v)=ᶠ[𝓝 z] R:=by
        filter_upwards [Bo.mem_nhds Bz] with w W
        have fy:=(fwd y (c.symm w) W.2).mdifferentiableAt (by simp)
        have gi:=(ci.contMDiffAt (c.open_target.mem_nhds W.1)).mdifferentiableAt (by simp)
        have eq(a:Ω):fderiv ℝ σ w a=leg y (c.symm w) (mfderiv PC PC c.symm w a):=by
          have p:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) w fy gi a
          rw [mfderiv_eq_fderiv] at p
          exact p
        change γ (c.symm w) (mfderiv PC PC c.symm w u) (mfderiv PC PC c.symm w v)=_
        rw [written y (c.symm w) W.2]
        change read y (σ w) (leg y (c.symm w) (mfderiv PC PC c.symm w u))
          (leg y (c.symm w) (mfderiv PC PC c.symm w v))=R w
        rw [←eq u,←eq v]
      exact ((Rs.contDiffAt (Bo.mem_nhds Bz)).congr_of_eventuallyEq pair).contDiffWithinAt
    exact c30rTod5_a_smooth_four_slot_original_angular_metric_is_smooth_as_its_actual_cap_bilinear_form
      X c.target (slot _ _) (slot _ _) (slot _ _) (slot _ _)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_mixed_counted_rim_owns_its_intrinsic_smooth_positive_angular_metric_in_every_genuine_filling_chart
