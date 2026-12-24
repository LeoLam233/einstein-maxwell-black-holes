import TOD4_S1_ACTUAL_PHYSICAL_CUT_CONE_CHART_TRANSITION_R3
import TOD4_S1_ACTUAL_ORIGINAL_OLD_CUT_NATIVE_ROOM_COORIENTED_R3
import TOD4_S1_ACTUAL_COORIENTED_NATIVE_ROOM_TRANSITION_R2
import TOD4_ACTUAL_EXTERIOR_ONE_R6

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M]

/-- Actual native room cooriented by the original physical future cone. -/
structure ActualS1PhysicalCutRoom (g : MetricField M) (V : ∀ x : M, TVec x) (S : Set M) where
  a : M
  e : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel
  U : Set M
  o : IsOpen U
  center : a∈U
  dom : U⊆(extChartAt STModel a).source
  tar : MapsTo (extChartAt STModel a) U e.target
  eq0 : ∀ x∈U,x∈S↔(e.symm (extChartAt STModel a x)).1=0
  jet : ∀ x∈U,x∈S→
    let d := extChartAt STModel a
    let l := (Prod.fst : ℝ×SpaceModel→ℝ)∘e.symm
    let C := ChartCausal (coordTensor g a) (writtenTime V a) (d x)
    ContDiffAt ℝ ∞ l (d x) ∧ (∀ w,C w→0<fderiv ℝ l (d x) w) ∧
      ContDiffAt ℝ ∞ e (e.symm (d x)) ∧
      ∃ L : (ℝ×SpaceModel)→L[ℝ]SpaceTimeModel,
        HasFDerivAt e L (e.symm (d x)) ∧ C (L ((1:ℝ),0))

def ActualS1PhysicalCutRoom.clock {g : MetricField M} {V : ∀ x : M,TVec x} {S : Set M}
    (I : ActualS1PhysicalCutRoom g V S) : M→ℝ :=
  fun x=>(I.e.symm (extChartAt STModel I.a x)).1

omit [IsManifold STModel ∞ M] in
theorem ActualS1PhysicalCutRoom.continuousOn_clock
    {g : MetricField M} {V : ∀ x : M,TVec x} {S : Set M}
    (I : ActualS1PhysicalCutRoom g V S) : ContinuousOn I.clock I.U := by
  exact continuous_fst.comp_continuousOn (I.e.continuousOn_symm.comp
    ((continuousOn_extChartAt I.a).mono I.dom) I.tar)

/-- Between two genuine original cut rooms, their positive side is
the same in a whole germ, even if neither room is based at the
overlap point. The derivative transporting the future column is
the actual ambient coordinate derivative. -/
theorem ActualS1PhysicalCutRoom.agrees_on_future_side
    {g : MetricField M} {V : ∀ x : M,TVec x} {S : Set M}
    (I J : ActualS1PhysicalCutRoom g V S) (x : M) (Xi : x∈I.U) (Xj : x∈J.U) (Xs : x∈S) :
    ∀ᶠ y in 𝓝 x,(0<I.clock y↔0<J.clock y) := by
  let ei := extChartAt STModel I.a
  let ej := extChartAt STModel J.a
  let d := ej∘ei.symm
  let lj : SpaceTimeModel→ℝ := Prod.fst∘J.e.symm
  let f := lj∘d
  let z := (I.e.symm (ei x)).2
  have E : I.e.symm (ei x)=(0,z) := Prod.ext ((I.eq0 x Xi).mp Xs) rfl
  have Z : (0,z)∈I.e.source := E ▸ I.e.map_target (I.tar Xi)
  have Z' : I.e (0,z)=ei x := E ▸ I.e.right_inv (I.tar Xi)
  have Xis := I.dom Xi
  have Xjs := J.dom Xj
  have cd : d (ei x)=ej x := congrArg ej (ei.left_inv Xis)
  obtain ⟨_,_,Es,L,LD,LC⟩ := I.jet x Xi Xs
  obtain ⟨SL,PL,_,_⟩ := J.jet x Xj Xs
  rw [E] at Es LD
  have Dc : ContDiffAt ℝ 1 d (ei x) := (actualTransition_contDiffAt_two Xis Xjs).of_le (by decide)
  have SD : ContDiffAt ℝ 1 lj (d (ei x)) := by
    rw [cd]
    exact SL.of_le (by simp)
  have DD : HasFDerivAt f ((fderiv ℝ lj (d (ei x))).comp (actualTransitionJacobian I.a J.a x))
      (ei x) := (SD.differentiableAt one_ne_zero).hasFDerivAt.comp _ (Dc.differentiableAt one_ne_zero).hasFDerivAt
  have pos : 0<fderiv ℝ f (I.e (0,z)) (L ((1:ℝ),0)) := by
    rw [Z',DD.fderiv,ContinuousLinearMap.comp_apply,cd]
    exact PL _ ((actualS1_native_jacobian_transports_true_future_cone g V Xis Xjs _).mp LC)
  have eic : ContinuousAt ei.symm (ei x) :=
    (continuousOn_extChartAt_symm I.a).continuousAt
      ((isOpen_extChartAt_target I.a).mem_nhds (ei.map_source Xis))
  let w : SpaceModel→SpaceTimeModel := fun y=>I.e (0,y)
  have w0 : w z=ei x := Z'
  have wc : ContinuousAt w z := by
    exact Es.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have WY : Tendsto (ei.symm∘w) (𝓝 z) (𝓝 x) := by
    have H := eic.tendsto.comp (show Tendsto w (𝓝 z) (𝓝 (ei x)) from w0 ▸ wc.tendsto)
    rw [ei.left_inv Xis] at H
    exact H
  have axis : ∀ᶠ y in 𝓝 z,(0,y)∈I.e.source :=
    ((continuous_const.prodMk continuous_id).continuousAt : ContinuousAt
      (fun y : SpaceModel=>((0:ℝ),y)) z).tendsto.eventually (I.e.open_source.eventually_mem Z)
  have WY' : Tendsto w (𝓝 z) (𝓝 (ei x)) := w0 ▸ wc.tendsto
  have shared : ∀ᶠ y in 𝓝 z,f (I.e (0,y))=0 := by
    filter_upwards [axis,WY.eventually (I.o.eventually_mem Xi),
      WY.eventually (J.o.eventually_mem Xj),
      WY'.eventually ((isOpen_extChartAt_target I.a).eventually_mem (ei.map_source Xis))] with y A B C T
    let q := ei.symm (I.e (0,y))
    have P : ei q=I.e (0,y) := ei.right_inv T
    have Q : q∈S := (I.eq0 q B).mpr (by rw [P,I.e.left_inv A])
    exact (J.eq0 q C).mp Q
  have E1 : ContDiffAt ℝ 1 I.e (0,z) := Es.of_le (by simp)
  have F1 : ContDiffAt ℝ 1 f (I.e (0,z)) := Z'.symm ▸ SD.comp _ Dc
  have A := actualS1_same_two_native_rooms_have_same_sign_germ I.e z Z f E1 F1 L LD pos shared
  rw [Z'] at A
  have Ec : ContinuousAt ei x := (continuousOn_extChartAt I.a).continuousAt
    ((isOpen_extChartAt_source I.a).mem_nhds Xis)
  filter_upwards [Ec.tendsto.eventually A,(isOpen_extChartAt_source I.a).eventually_mem Xis] with y Y P
  have Eq : f (ei y)=J.clock y := by
    change lj (ej (ei.symm (ei y)))=_
    rw [ei.left_inv P]
    rfl
  rw [Eq] at Y
  exact Y.1

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1PhysicalCutRoom.continuousOn_clock
#print axioms EMClassification.Tod4.ActualS1PhysicalCutRoom.agrees_on_future_side