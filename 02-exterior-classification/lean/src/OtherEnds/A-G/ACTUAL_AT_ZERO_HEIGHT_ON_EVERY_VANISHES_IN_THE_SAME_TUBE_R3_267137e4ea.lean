import TOD6_OTHER_END_ACTUAL_THE_INTRINSIC_MANIFOLD_HEIGHT_COLUMN_OF_THE_SECOND_EXPONENTIAL_AT_EVERY_DISPLACED_ZERO_HEIGHT_POINT_IS_ITS_OWN_REAL_TRANSVERSE_VECTOR_WITHOUT_ANY_WRITTEN_FRAME_R2
import TOD6_OTHER_END_ACTUAL_BOTH_SPACELIKE_COLUMNS_AND_THE_LONGITUDINAL_COLUMN_OF_THE_ACTUAL_SECOND_EXPONENTIAL_AT_ZERO_HEIGHT_ARE_THE_MANIFOLD_DERIVATIVES_OF_THE_VERY_SAME_DISPLACED_FIRST_DISK_R5
import TOD6_OTHER_END_ACTUAL_ALL_INTRINSIC_COMPONENTS_OF_THE_GENUINE_TUBE_METRIC_AT_ANY_REAL_ORIGINAL_TIME_ARE_SIMULTANEOUSLY_THE_SAME_RESTARTED_ZERO_TIME_COMPONENTS_ON_ONE_COMMON_THREE_PARAMETER_WIDTH
import TOD6_OTHER_END_ACTUAL_ON_ONE_AND_THE_SAME_ORIGINAL_ORDINARY_COMPACT_UNIT_FLOW_THE_COMPLETE_TRUE_TUBE_HAS_POSITIVE_CLOCK_CANONICAL_NULL_TRANSVERSE_AND_EXACT_UNIT_SCREEN_PAIRINGS_AT_EVERY_REAL_TIME_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.OwnsActualAllTimeZeroHeightRadialPairings
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ → ∀ z:P,∀ s:ℝ,
    let F:=H.originalMarkedOrbitDisk (γ z) (E z) a
    let k:=H.originalMarkedOrbitRadial (γ z) L (E z) (a,s)
    let α:=H.g (F s) (H.timeDirection (F s)) (velocity F s)/H.g (F s) (H.timeDirection (F s)) k
    let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
    let x:OriginalGeneratorTubeParameters:=(0,(a,s))
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    1/2<α ∧ α<2 ∧ H.originalIntrinsicTwoSlot Ψ x (0,(0,1)) n=α ∧
      (∀ u:ℝ×ℝ,H.originalIntrinsicTwoSlot Ψ x (0,(u,0)) n=0) ∧
      0<H.g (Ψ x) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x n) (H.timeDirection (Ψ x))

theorem ClassificationInput.other_end_actual_native_radial_timestamp_and_spatial_pairings_on_the_entire_zero_height_first_disk_are_its_physical_clock_and_zero
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) (hK:H.OwnsOriginalPositiveClockThroughoutEveryRealTubeTime γ L E)
    (hN:H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E):H.OwnsActualAllTimeZeroHeightRadialPairings γ L W E:=by
  obtain ⟨I,η,_,_,hη,_,_,hAt⟩:=hA
  obtain ⟨δ,hδ,hC⟩:=hK
  obtain ⟨ν,hν,hNorm⟩:=hN
  refine ⟨min η (min δ ν),lt_min hη (lt_min hδ hν),?_⟩
  intro a ha z s
  let F:=H.originalMarkedOrbitDisk (γ z) (E z) a
  let k:=H.originalMarkedOrbitRadial (γ z) L (E z) (a,s)
  let N:=H.originalMarkedOrbitTransverse (γ z) L W (E z) (a,s)
  let g:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (F s)
  let X:(ℝ×ℝ)→L[ℝ]SpaceTimeModel:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun b:ℝ×ℝ=>H.originalMarkedOrbitDisk (γ z) (E z) b s) a
  let α:=g (H.timeDirection (F s)) (velocity F s)/g (H.timeDirection (F s)) k
  let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
  let x:OriginalGeneratorTubeParameters:=(0,(a,s))
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let A:=mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x
  have hw:‖((0:ℝ),a)‖<η:=by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)];exact ha.trans_le (min_le_left _ _)
  obtain ⟨i,_,hS,_⟩:=hAt (0,a) hw z s
  let p:=γ i 0
  have hd:DifferentiableAt ℝ ((extChartAt STModel p) ∘ Ψ) x:=hS.2.differentiableAt (by norm_num)
  have hf:MDifferentiableAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x:=(H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p Ψ x n n hS.1 hd).1
  obtain ⟨hVal,hRN⟩:=H.other_end_actual_the_zero_height_intrinsic_radial_column_of_the_genuine_second_exponential_is_its_original_canonical_transverse_at_the_same_disk_point p (γ z) L W (E z) a s hS.1 hd
  obtain ⟨_,hXV,hTV⟩:=H.other_end_actual_on_the_whole_zero_height_screen_the_true_two_stage_map_owns_exactly_the_spatial_and_temporal_columns_of_its_own_first_disk (γ z) L W (E z) a s hf
  obtain ⟨_,_,hlo,hhi,hVel⟩:=hC a (ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))) z s
  obtain ⟨_,_,_,hKN,hXN,hYN,_,hPast⟩:=hNorm a (ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))) z s
  have hBase:Ψ x=F s:=hVal
  have hRad:(show SpaceTimeModel from A n)=N:=hRN
  have hSlot(u:OriginalGeneratorTubeParameters)(v:SpaceTimeModel)(he:(show SpaceTimeModel from A u)=v):
      H.originalIntrinsicTwoSlot Ψ x u n=g v N:=by
    change H.g (Ψ x) (A u) (A n)=H.g (F s) v N
    calc
      _=H.g (F s) (A u) (A n):=congrArg (fun q:M=>H.g q (A u) (A n)) hBase
      _=_:=congrArg₂ (fun x y:SpaceTimeModel=>g x y) he hRad
  have hv:(show SpaceTimeModel from A (0,(0,1)))=α • k:=hTV.trans hVel
  have hTime:H.originalIntrinsicTwoSlot Ψ x (0,(0,1)) n=α:=by
    have he:=hSlot (0,(0,1)) (α • k) hv
    calc
      _=g (α • k) N:=he
      _=α*g k N:=by rw [g.map_smul α k];rfl
      _=α:=by rw [show g k N=1 from hKN,mul_one]
  refine ⟨hlo,hhi,hTime,?_,?_⟩
  · intro u
    have h1:g (X (1,0)) N=0:=hXN
    have h2:g (X (0,1)) N=0:=hYN
    have hu:u=u.1 • ((1,0):ℝ×ℝ)+u.2 • ((0,1):ℝ×ℝ):=by ext <;> simp
    let θ:(ℝ×ℝ)→L[ℝ]ℝ:=(g N).comp X
    have flip(w:ℝ×ℝ):g (X w) N=θ w:=(actualMetric_symmetry H.g H.lorentz (F s)) (X w) N
    have z₁:θ (1,0)=0:=(flip _).symm.trans h1
    have z₂:θ (0,1)=0:=(flip _).symm.trans h2
    have zz:θ u=u.1*θ (1,0)+u.2*θ (0,1):=by
      simpa only [map_add,map_smul,smul_eq_mul] using congrArg θ hu
    have z₃:u.1*θ (1,0)+u.2*θ (0,1)=0:=by rw [z₁,z₂,mul_zero,mul_zero,add_zero]
    exact (hSlot (0,(u,0)) (X u) (hXV u)).trans ((flip u).trans (zz.trans z₃))
  · have hBaseT:H.g (Ψ x) (A n) (H.timeDirection (Ψ x))=g N (H.timeDirection (F s)):=calc
      _=H.g (F s) (A n) (H.timeDirection (F s)):=congrArg (fun q:M=>H.g q (A n) (H.timeDirection q)) hBase
      _=_:=congrArg (fun v:SpaceTimeModel=>g v (H.timeDirection (F s))) hRad
    exact (congrArg (fun t:ℝ=>0<t) hBaseT).mpr hPast
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_radial_timestamp_and_spatial_pairings_on_the_entire_zero_height_first_disk_are_its_physical_clock_and_zero
