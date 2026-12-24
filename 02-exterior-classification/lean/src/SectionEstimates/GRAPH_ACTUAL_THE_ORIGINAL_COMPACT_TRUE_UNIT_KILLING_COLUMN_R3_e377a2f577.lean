import TOD4_STATIONARY_CORE_ACTUAL_NORMALIZED_AVERAGE_TRUE_UNIT_AND_POSITIVE_R5
import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_INTERVAL_ALL_FDERIV_R5
import DOC_ACTUAL_FLOWBOX_JOINT_DERIVATIVE
import TOD4_STATIONARY_CORE_ACTUAL_AFFINE_TIME_MOVES_ORIGINAL_NULL_TEMPORALITY_R3

open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff Interval
namespace EMClassification
open Tod4
noncomputable section

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 16000000 in
/-- C30R (time) in the true stationary spacetime. Integrate the
actual reparametrized original temporal function, with the actual
smooth monotone cutoff. The derivative along the very same Killing
field is one, while on every causal test vector it retains the
original strict sign. There is exactly one integrated function. -/
theorem ClassificationInput.actualGraph_on_its_true_compact_stationary_tube_the_same_temporal_average_pays_differential_and_unit_generator
    (H : ClassificationInput (M:=M) (S:=S)) (R : ℝ) (R0 : 0<R)
    (v : M→ℝ) (vS : ContMDiff STModel RModel ∞ v)
    (η : ℝ→ℝ) (ηS : ContDiff ℝ ∞ η) (η0 : ∀ t,0≤deriv η t)
    (K : Set M)
    (past : ∀ p∈K,η (v (H.flow.eval (-R) p))=0)
    (future : ∀ p∈K,η (v (H.flow.eval R p))=1)
    (positive : ∀ p∈K,∀ t∈Icc (-R) R,∀ w : TVec (H.flow.eval t p),
      FutureCausal H.g H.timeDirection (H.flow.eval t p) w→
      0<actualStationaryRealTangent (mfderiv STModel RModel v (H.flow.eval t p) w)) :
    let a := fun p : M=>∫ t in (0:ℝ)..1,2*R*η (v (H.flow.eval (-R+2*R*t) p))
    ContMDiff STModel RModel ∞ a ∧
    ∀ p∈K,actualStationaryRealTangent (mfderiv STModel RModel a p (H.T p))=1 ∧
      ∀ w : TVec p,FutureCausal H.g H.timeDirection p w→0<actualStationaryRealTangent (mfderiv STModel RModel a p w) := by
  intro a
  let α := fun t : ℝ=>-R+2*R*t
  have αD : ContDiff ℝ ∞ α := contDiff_const.add (contDiff_const.mul contDiff_id)
  have αmem (t : ℝ) (T : t∈Icc (0:ℝ) 1) : α t∈Icc (-R) R := by
    have hp : 0≤2*R := by positivity
    have low := mul_nonneg hp T.1
    have high := mul_le_mul_of_nonneg_left T.2 hp
    change -R≤-R+2*R*t ∧ -R+2*R*t≤R
    constructor <;> linarith only [low,high]
  let A (p : M) (q : SpaceTimeModel×ℝ) := v (H.flow.eval (α q.2) ((extChartAt STModel p).symm q.1))
  let k (p : M) (q : SpaceTimeModel×ℝ) := 2*R*η (A p q)
  let f (p : M) (y : SpaceTimeModel) := ∫ t in (0:ℝ)..1,k p (y,t)
  have AS (p : M) (y : SpaceTimeModel) (Y : y∈(extChartAt STModel p).target) (s : ℝ) :
      ContDiffAt ℝ ∞ (A p) (y,s) := by
    let e := extChartAt STModel p
    have ef : ContMDiffAt STModel STModel ∞ e.symm y :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds Y)
    have fstS : ContMDiff 𝓘(ℝ,SpaceTimeModel×ℝ) STModel ∞ (Prod.fst : SpaceTimeModel×ℝ→SpaceTimeModel) :=
      contMDiff_iff_contDiff.mpr contDiff_fst
    have af : ContMDiff 𝓘(ℝ,SpaceTimeModel×ℝ) RModel ∞ (α∘(Prod.snd : SpaceTimeModel×ℝ→ℝ)) :=
      contMDiff_iff_contDiff.mpr (αD.comp contDiff_snd)
    have pair : ContMDiffAt 𝓘(ℝ,SpaceTimeModel×ℝ) (RModel.prod STModel) ∞
        (fun q : SpaceTimeModel×ℝ=>(α q.2,e.symm q.1)) (y,s) :=
      af.contMDiffAt.prodMk (ef.comp (y,s) fstS.contMDiffAt)
    have P : ContMDiffAt 𝓘(ℝ,SpaceTimeModel×ℝ) RModel ∞ (A p) (y,s) :=
      (vS.comp H.flow_smooth).contMDiffAt.comp (y,s) pair
    exact contMDiffAt_iff_contDiffAt.mp P
  have KS (p : M) (y : SpaceTimeModel) (Y : y∈(extChartAt STModel p).target) (s : ℝ) :
      ContDiffAt ℝ ∞ (k p) (y,s) :=
    contDiffAt_const.mul (ηS.contDiffAt.comp (y,s) (AS p y Y s))
  have fS (p : M) : ContDiffOn ℝ ∞ (f p) (extChartAt STModel p).target :=
    gnc_actual_smooth_parameter_integral_on_open (k p) _ (isOpen_extChartAt_target p)
      (fun y Y s _=>KS p y Y s)
  have afSame (p : M) : a=ᶠ[𝓝 p](f p∘extChartAt STModel p) := by
    have E : ∀ᶠ y in 𝓝 p,y∈(extChartAt STModel p).source :=
      (isOpen_extChartAt_source (I:=STModel) p).eventually_mem (mem_extChartAt_source (I:=STModel) p)
    filter_upwards [E] with y Y
    change (∫ t in (0:ℝ)..1,2*R*η (v (H.flow.eval (α t) y)))=
      ∫ t in (0:ℝ)..1,2*R*η (v (H.flow.eval (α t) ((extChartAt STModel p).symm (extChartAt STModel p y))))
    rw [(extChartAt STModel p).left_inv Y]
  have center (p : M) := (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have eD (p : M) : ContMDiffAt STModel STModel ∞ (extChartAt STModel p) p := by
    have Z : (extChartAt STModel p).source ∈ 𝓝 p :=
      (isOpen_extChartAt_source (I:=STModel) p).mem_nhds (mem_extChartAt_source (I:=STModel) p)
    exact (contMDiffOn_extChartAt (I:=STModel) (x:=p) (n:=∞)).contMDiffAt
      (by simpa only [extChartAt_source] using Z)
  have fD (p : M) : ContMDiffAt STModel RModel ∞ (f p) (extChartAt STModel p p) :=
    (contMDiffOn_iff_contDiffOn.mpr (fS p)).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (center p))
  have aS (p : M) : ContMDiffAt STModel RModel ∞ a p :=
    ((fD p).comp p (eD p)).congr_of_eventuallyEq (afSame p)
  refine ⟨aS,?_⟩
  intro p PK
  let e := extChartAt STModel p
  let x := e p
  let T := chartForward p p (H.T p)
  have eDr : MDifferentiableAt STModel STModel e p := (eD p).mdifferentiableAt (by simp)
  have Hf : MDifferentiableAt STModel RModel (f p) x := (fD p).mdifferentiableAt (by simp)
  have aRead (w : TVec p) :
      actualStationaryRealTangent (mfderiv STModel RModel a p w)=
        fderiv ℝ (f p) x (chartForward p p w) := by
    rw [(afSame p).mfderiv_eq]
    have E := congrArg (fun L : TVec p→L[ℝ] TangentSpace RModel ((f p∘e) p)=>
      actualStationaryRealTangent (L w)) (mfderiv_comp p Hf eDr)
    rw [mfderiv_eq_fderiv] at E
    exact E
  obtain ⟨pc,vel⟩ := H.complete_generator p
  let c := fun t : ℝ=>H.flow.eval t p
  have c0 : c 0=p := H.flow.zero p
  have ce0 : c 0∈e.source := c0.symm ▸ mem_extChartAt_source p
  have cd : MDifferentiableAt RModel STModel c 0 := pc.contMDiffAt.mdifferentiableAt (by simp)
  have cx : (e∘c) 0=x := congrArg e c0
  have cder := (chronologyActualForwardChartJet c p 0 cd ce0).1
  change HasDerivAt (e∘c) (chartForward p (c 0) (velocity c 0)) 0 at cder
  have vv : velocity c 0=H.T (c 0) := vel 0
  rw [vv,c0] at cder
  have cder' : HasDerivAt (e∘c) T 0 := cder
  let Wa := η∘v
  have Wac : Continuous (fun s : ℝ=>Wa (H.flow.eval s p)) :=
    (ηS.continuous.comp vS.continuous).comp pc.continuous
  have germ : ∀ᶠ t in 𝓝 (0:ℝ),∀ s∈Icc (0:ℝ) 1,η (A p ((e∘c) t,s))=Wa (H.flow.eval (α s) (H.flow.eval t p)) := by
    filter_upwards [pc.continuous.continuousAt.tendsto.eventually ((isOpen_extChartAt_source p).mem_nhds ce0)]
      with t TT s _
    change η (v (H.flow.eval (α s) (e.symm (e (c t)))))=η (v (H.flow.eval (α s) (c t)))
    rw [e.left_inv TT]
  obtain ⟨one,temporal⟩ :=
    actualStationary_normalized_true_core_average_unit_and_temporal H.flow Wa p R R0 Wac
      (past p PK) (future p PK) (A p) η e.target (isOpen_extChartAt_target p) x T (center p) (e∘c) cx
      cder' (fun y Y t _=>AS p y Y t) ηS (fun t _=>η0 _) germ
  refine ⟨(aRead (H.T p)).trans one,fun w W=>?_⟩
  rw [aRead]
  apply temporal
  intro t tI
  let s := α t
  let ψ := H.flow.eval s
  have Bs : ContMDiffAt STModel STModel ∞ e.symm x :=
    (contMDiffOn_extChartAt_symm (I:=STModel) (x:=p) (n:=∞)).contMDiffAt
      ((isOpen_extChartAt_target (I:=STModel) p).mem_nhds (center p))
  have Db : MDifferentiableAt STModel STModel e.symm x := Bs.mdifferentiableAt (by simp)
  have Dψ : MDifferentiableAt STModel STModel ψ (e.symm x) :=
    (H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
  have DV : MDifferentiableAt STModel RModel v (ψ (e.symm x)) :=
    vS.contMDiffAt.mdifferentiableAt (by simp)
  have D0 : e.symm x=p := e.left_inv (mem_extChartAt_source p)
  have ww : mfderiv STModel STModel e.symm x (chartForward p p w)=w :=
    chartBackward_forward p p (mem_extChartAt_source p) w
  have pp := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=> L (chartForward p p w))
    (mfderiv_comp x (DV.comp (e.symm x) Dψ) Db)
  have p' := congrArg (fun L : TVec (e.symm x)→L[ℝ]ℝ=>L w)
    (mfderiv_comp (e.symm x) DV Dψ)
  rw [mfderiv_eq_fderiv] at pp
  change fderiv ℝ (fun y=>A p (y,t)) x (chartForward p p w)=
    (mfderiv STModel RModel (v∘ψ) (e.symm x)
      (mfderiv STModel STModel e.symm x (chartForward p p w)) : ℝ) at pp
  rw [ww] at pp
  change (mfderiv STModel RModel (v∘ψ) (e.symm x) w : ℝ)=
    (mfderiv STModel RModel v (ψ (e.symm x)) (mfderiv STModel STModel ψ (e.symm x) w) : ℝ) at p'
  rw [p',D0] at pp
  have pPos := positive p PK s (αmem t tI) _ (H.stationary_futureCausal s p w W)
  have J := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L (chartForward p p w))
    (gnc_actual_joint_smooth_left_slice_hasFDerivAt (A p) x t (AS p x (center p) t)).fderiv
  rw [←J,pp]
  exact pPos

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraph_on_its_true_compact_stationary_tube_the_same_temporal_average_pays_differential_and_unit_generator
