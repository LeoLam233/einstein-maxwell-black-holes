import TOD4_S1_ACTUAL_ORIGINAL_CUT_RANGE_NATIVE_EXACT_R3
import TOD4_S1_ACTUAL_ORIGINAL_WRITTEN_CUT_EVERY_TANGENT_POSITIVE_R3
import TOD4_S1_ACTUAL_EXISTING_CUT_ROOM_STRICT_FUTURE_CONORMAL_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The original H and actual spacelike old cut give a cooriented
room on a genuine open neighborhood. This verifies the sign of
the derivative at every old cut point in that room, not only at
its centre and without any assumption on the Killing direction. -/
theorem ClassificationInput.actualS1_old_original_cut_produces_cooriented_native_room
    (H : ClassificationInput (M:=M) (S:=S)) (x : S) :
    let p := H.cut.inclusion x
    let d := extChartAt STModel p
    let G := coordTensor H.g p
    let V := writtenTime H.timeDirection p
    ∃ (e : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel) (U : Set M),
      IsOpen U ∧ p∈U ∧ U⊆d.source ∧ MapsTo d U e.target ∧
      (∀ y∈U,y∈range H.cut.inclusion↔(e.symm (d y)).1=0) ∧
      (∀ y∈U,y∈range H.cut.inclusion→
        let ℓ := (Prod.fst : ℝ×SpaceModel→ℝ)∘e.symm
        ContDiffAt ℝ ∞ ℓ (d y) ∧
        (∀ w,ChartCausal G V (d y) w→0<fderiv ℝ ℓ (d y) w) ∧
        ContDiffAt ℝ ∞ e (e.symm (d y)) ∧
        ∃ L : (ℝ×SpaceModel)→L[ℝ]SpaceTimeModel,
          HasFDerivAt e L (e.symm (d y)) ∧
          ChartCausal G V (d y) (L ((1:ℝ),0))) := by
  intro p d G V
  let c := extChartAt CutModel x
  let q : SpaceModel→M := H.cut.inclusion∘c.symm
  let f : SpaceModel→SpaceTimeModel := d∘q
  let v := chartForward p p (H.timeDirection p)
  have pD : p∈d.source := mem_extChartAt_source p
  have dp : d p∈d.target := d.map_source pD
  have co := H.actualLocalCut_written_smooth x
  let O := c.target∩q ⁻¹' d.source
  have Oo : IsOpen O := co.1
  have cO : c x∈O := co.2.1
  have Fs : ContDiffOn ℝ ∞ f O := co.2.2
  have C : ChartCone G d.target V :=
    actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
      H.timelike_direction p (Subset.refl _)
  obtain ⟨e,ex,ex0,read,old⟩ := H.actualS1_original_cut_native_room_reads_whole_cut x
  have exactV : V (d p)=v := by
    change mfderiv STModel STModel d (d.symm (d p)) (H.timeDirection (d.symm (d p)))=v
    rw [d.left_inv pD]
    rfl
  have time := C.time (d p) dp
  rw [exactV] at time
  have Bc : ContinuousAt (chartB G) (d p) :=
    (actualChartB_smooth H.g H.g_smooth p).continuousOn.continuousAt
      ((isOpen_extChartAt_target p).mem_nhds dp)
  have Vc : ContinuousAt V (d p) := C.continuous.continuousAt
    ((isOpen_extChartAt_target p).mem_nhds dp)
  have PairC : ContinuousAt (fun z=>(chartB G z) v (V z)) (d p) :=
    (Bc.clm_apply continuousAt_const).clm_apply Vc
  have Qc : ContinuousAt (fun z=>(chartB G z) v v) (d p) :=
    (Bc.clm_apply continuousAt_const).clm_apply continuousAt_const
  have openTime : ∀ᶠ z in 𝓝 (d p),ChartTimelike G V z v := by
    have N : chartB G (d p) v (V (d p))<0 := by rwa [exactV]
    filter_upwards [Qc.eventually (Iio_mem_nhds time),PairC.eventually (Iio_mem_nhds N)] with z A B
    exact ⟨A,B⟩
  have E0 : e.symm (d p)=(0,c x) := ex0 ▸ e.left_inv ex
  have et : d p∈e.target := ex0 ▸ e.map_source ex
  have invC : ContinuousAt (fun z=>(e.symm z).2) (d p) :=
    continuous_snd.continuousAt.comp
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds et))
  have smallO : ∀ᶠ z in 𝓝 (d p),(e.symm z).2∈O := by
    apply invC
    simpa only [E0] using Oo.mem_nhds cO
  have dc : ContinuousAt d p := (continuousOn_extChartAt p).continuousAt
    ((isOpen_extChartAt_source p).mem_nhds pD)
  have good : ∀ᶠ y in 𝓝 p,y∈d.source ∧ (e.symm (d y)).2∈O ∧ ChartTimelike G V (d y) v ∧
      d y∈e.target ∧ (y∈range H.cut.inclusion↔(e.symm (d y)).1=0) := by
    filter_upwards [(isOpen_extChartAt_source p).eventually_mem pD,dc.tendsto.eventually smallO,
      dc.tendsto.eventually openTime,old] with y P Q R S
    exact ⟨P,Q,R,S⟩
  obtain ⟨U,UG,Uo,pU⟩ := mem_nhds_iff.mp good
  refine ⟨e,U,Uo,pU,(fun y Y=>(UG Y).1),(fun y Y=>(UG Y).2.2.2.1),
    (fun y Y=>(UG Y).2.2.2.2),?_⟩
  intro y Y cut
  obtain ⟨Ys,wO,vT,etY,hCut⟩ := UG Y
  let w := (e.symm (d y)).2
  have zero : (e.symm (d y)).1=0 := hCut.mp cut
  have back : e.symm (d y)=(0,w) := Prod.ext zero rfl
  have W : (0,w)∈e.source := back ▸ e.map_target etY
  have wy : e (0,w)=d y := back ▸ e.right_inv etY
  have FY : f w=d y := by
    rw [←wy,read W]
    change f w=(0:ℝ) • v+f w
    rw [zero_smul,zero_add]
  let B := chartB G (d y)
  let P := fun z : ℝ×SpaceModel=>z.1 • v+f z.2
  have near : e=ᶠ[𝓝 ((0:ℝ),w)] P :=
    (e.open_source.eventually_mem W).mono (fun _ H=>read H)
  have S := Fs.contDiffAt (Oo.mem_nhds wO)
  have S' : ContDiffAt ℝ ∞ f w := S
  have Ccomp : ContDiffAt ℝ ∞ (f∘(Prod.snd : ℝ×SpaceModel→SpaceModel)) (0,w) :=
    S'.comp (0,w) contDiff_snd.contDiffAt
  have LPart : ContDiffAt ℝ ∞ (fun z : ℝ×SpaceModel=>z.1 • v) (0,w) :=
    (contDiff_fst.smul contDiff_const).contDiffAt
  have PS : ContDiffAt ℝ ∞ P (0,w) := LPart.add Ccomp
  let J := fderiv ℝ f w
  let T : ℝ→L[ℝ]SpaceTimeModel := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let D := T.comp (ContinuousLinearMap.fst ℝ ℝ SpaceModel)+
    J.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  have DP : HasFDerivAt P D (0,w) :=
    (T.hasFDerivAt.comp (0,w) (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt).add
      ((S.differentiableAt (by simp)).hasFDerivAt.comp (0,w)
        (ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt)
  have Gp (a : SpaceModel) (N : a≠0) : 0<B (J a) (J a) := by
    have R := H.actualS1_original_old_cut_native_tangent_is_spacelike_on_whole_chart x w wO.1 wO.2 a N
    change 0<chartB G (f w) (J a) (J a) at R
    rwa [FY] at R
  have dY : d y∈d.target := d.map_source Ys
  obtain ⟨A,H'⟩ := actualS1_existing_cut_room_inverse_reads_true_future_conormal
    e w W (PS.congr_of_eventuallyEq near) B (C.metric _ dY).2.2
    v (V (d y)) (C.time _ dY) vT.1 vT.2 J Gp D (DP.congr_of_eventuallyEq near) (fun _=>rfl)
  rw [wy] at A H'
  refine ⟨A,(fun w W=>H' w W.1 W.2),?_,D,?_,?_⟩
  · rw [back]; exact PS.congr_of_eventuallyEq near
  · rw [back]; exact DP.congr_of_eventuallyEq near
  · have dv : D ((1:ℝ),0)=v := by simp [D,T]
    rw [dv]
    exact ⟨vT.1.le,vT.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_old_original_cut_produces_cooriented_native_room
