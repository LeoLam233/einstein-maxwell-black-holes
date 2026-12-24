import TOD4_TOD5_S1_ACTUAL_FIRST_TEMPORAL_ROOM_PAYS_A_REAL_LABELLED_NATIVE_FLOW_AND_ITS_OWN_SMOOTH_ODE_GERM_R4
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_NATIVE_TEMPORAL_PRODUCT_LIFTS_TO_THE_SAME_LABELLED_SOURCE_WITH_ITS_TRUE_ODE_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3300000 in
/-- Every point of one actual first-clock native open room has
its own smooth flow product written in the exact first temporal
height. The product lifted to the same original source retains
that physical jet, inverse and true normalized ODE. -/
theorem ClassificationInput.actualS1_actual_first_temporal_native_room_builds_its_own_labelled_smooth_exact_clock_product
    (H : ClassificationInput (M:=M) (S:=S))
    (π : X→M) (τ : X→ℝ) (V : (y : M)→TVec y)
    (A : OpenPartialHomeomorph X M) (p : M) (U : Set X)
    (Uo : IsOpen U) (US : U⊆A.source) (read : EqOn π A A.source)
    (src : MapsTo π U (extChartAt STModel p).source)
    (τS : ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘A.symm) (A '' U))
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (fut : ∀ x∈U,FutureTimelike H.g H.timeDirection (π x) (V (π x)))
    (x₀ : X) (X₀ : x₀∈U) :
    let e := extChartAt STModel p
    let g := coordTensor H.g p
    let a := H.actualS1AuxiliaryWrittenMetric V p
    let Vp := writtenTime V p
    let β := τ∘A.symm∘e.symm
    (∀ x∈U,∀ v : SpaceTimeModel,chartB a (e (π x)) v v=1 →
      chartB g (e (π x)) v v≤0→chartB g (e (π x)) v (Vp (e (π x)))≤0→
      (1/2:ℝ)≤fderiv ℝ β (e (π x)) v) →
    ∃ (N : ActualS1PhysicalTemporalNativeRoom π τ V)
      (E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
      (F : OpenPartialHomeomorph (ℝ×SpaceModel) X),
      N.p=p ∧ N.A=A ∧
      (τ x₀,0)∈F.source ∧ F (τ x₀,0)=x₀ ∧ F.target⊆U ∧ E (τ x₀,0)=e (π x₀) ∧
      ContDiffAt ℝ ∞ E.symm (e (π x₀)) ∧
      (∃ L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel,HasFDerivAt E L.toContinuousLinearMap (τ x₀,0)) ∧
      (∀ w∈E.source,ContDiffAt ℝ ∞ E w) ∧
      ∀ w∈F.source,w∈E.source∧τ (F w)=w.1∧E w=e (π (F w))∧
        N.readsArc (fun s=>F (s,w.2)) w.1 := by
  intro e g a Vp β margin
  let L := A.trans (actualS1PhysicalOpenExtendedChart p)
  have LU : U⊆L.source := by
    intro x X
    refine ⟨US X,?_⟩
    change A x∈e.source
    rw [←read (US X)]
    exact src X
  let J := L '' U
  have Jo : IsOpen J := L.isOpen_image_of_subset_source Uo LU
  have Js : J⊆e.target := by rintro _ ⟨x,X,rfl⟩; exact e.map_source (LU X).2
  have Lread (x : X) (X : x∈U) : L x=e (π x) := by
    change e (A x)=e (π x)
    rw [read (US X)]
  have maps : MapsTo e.symm J (A '' U) := by
    rintro _ ⟨x,X,rfl⟩
    exact ⟨x,X,(e.left_inv (LU X).2).symm⟩
  have βS : ContDiffOn ℝ ∞ β J := contMDiffOn_iff_contDiffOn.mp
    (τS.comp ((contMDiffOn_extChartAt_symm p).mono Js) maps)
  have Wd : ContDiffOn ℝ ∞ Vp J := fun z Z=>(VS p z (Js Z)).contDiffWithinAt
  have Bopen : IsOpen (A '' U) := A.isOpen_image_of_subset_source Uo US
  have BT (y : M) (Y : y∈A '' U) : H.g y (V y) (V y)<0 := by
    obtain ⟨x,X,rfl⟩ := Y
    rw [←read (US X)]
    exact (fut x X).1
  obtain ⟨_,_,_,pos,_⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection V p (A '' U) Bopen BT VS
  have Pos (z : SpaceTimeModel) (Z : z∈J) : ∀ w≠(0:SpaceTimeModel),0<chartB a z w w :=
    pos z ⟨Js Z,maps Z⟩
  have T (z : SpaceTimeModel) (Z : z∈J) : chartB g z (Vp z) (Vp z)<0 := by
    obtain ⟨x,X,rfl⟩ := Z
    rw [Lread x X]
    rw [chartB_read_time H.g V p (π x) (src X)]
    change H.g (π x) (chartBackward p (π x) (writtenTime V p (e (π x)))) (V (π x))<0
    have W : writtenTime V p (e (π x))=chartForward p (π x) (V (π x)) := by
      change chartForward p (e.symm (e (π x))) (V (e.symm (e (π x))))=_
      rw [e.left_inv (src X)]
    rw [W,chartBackward_forward p (π x) (src X)]
    exact (fut x X).1
  have M (z : SpaceTimeModel) (Z : z∈J) (w : SpaceTimeModel) :
      chartB a z w w=1→chartB g z w w≤0→chartB g z w (Vp z)≤0→
      (1/2:ℝ)≤fderiv ℝ β z w := by
    obtain ⟨x,X,rfl⟩ := Z
    rw [Lread x X]
    exact margin x X w
  have b₀ : β (L x₀)=τ x₀ := by
    change τ (L.symm (L x₀))=τ x₀
    rw [L.left_inv (LU X₀)]
  have z₀ : L x₀∈J := ⟨x₀,X₀,rfl⟩
  obtain ⟨E,E₀,Efirst,_,Ei,Ed,Er⟩ :=
    H.actualS1_first_true_temporal_clock_builds_its_genuine_product_with_original_vertical_and_full_center_jet
      p J Jo Js (L x₀) z₀ a β βS Vp Wd T Pos M
  rw [b₀] at E₀ Efirst Ed
  obtain ⟨ZS,_⟩ := actualS1_same_temporal_half_margin_produces_original_future_unit_vertical_field
    g a J Jo β βS Vp Wd T Pos M
  have QJ (x : X) (X : x∈U) : e (π x)∈J := ⟨x,X,Lread x X⟩
  let N : ActualS1PhysicalTemporalNativeRoom π τ V :=
    { A := A,p := p,U := U,openU := Uo,inA := US,physical := read,inChart := src,
      temporalD := fun x X=>(βS.contDiffAt (Jo.mem_nhds (QJ x X))).differentiableAt (by simp),
      velS := fun x X=>(ZS.contDiffAt (Jo.mem_nhds (QJ x X))).of_le (by simp) }
  have r₀ : E (τ x₀,0)=N.nativeChart x₀ := Efirst
  obtain ⟨F,F₀,Fc,FT,Fr⟩ := actualS1_the_true_native_temporal_product_lifts_as_one_actual_open_same_labelled_ODE_product
    π τ V N E x₀ X₀ 0 E₀ r₀ (fun q Q=>(Er q Q).1) (fun q Q=>(Er q Q).2.2)
  refine ⟨N,E,F,rfl,rfl,F₀,Fc,FT,Efirst.trans (Lread x₀ X₀),?_,Ed,fun w W=>(Er w W).2.1,?_⟩
  · rwa [Lread x₀ X₀] at Ei
  · intro w W
    obtain ⟨E',v,ev,ode⟩ := Fr w W
    exact ⟨E',v,ev.symm.trans (N.nativeChart_read (FT (F.map_source W))),ode⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_first_temporal_native_room_builds_its_own_labelled_smooth_exact_clock_product

