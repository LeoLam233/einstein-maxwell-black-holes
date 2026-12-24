import TOD4_TOD5_S1_ACTUAL_THE_SAME_WRITTEN_WEAK_ROOM_PAYS_CLOSED_HEIGHT_BOUNDS_AND_A_WORKING_TUBE_AT_EVERY_REAL_CONTACT_R4
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_CLOSED_HEIGHT_PAYS_A_PRODUCT_TUBE_INSIDE_ITS_OWN_COMPACT_CLOCK_BALL_R2
namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

/-- A local pre-deformation receipt on one genuine receiving
chart. The closed height Lipschitz price, the true positive-gap
weak differential, the physical metric, and the signed clock
are all read in this very same product room. -/
structure ActualS1NativePreSmoothingRoom
    (u : SpaceModel→ℝ) (τ : ℝ×SpaceModel→ℝ)
    (g : (ℝ×SpaceModel)→(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    (Y Yplus : Set SpaceModel) (K : Set (ℝ×SpaceModel)) where
  tube : ℝ
  tube_pos : 0<tube
  c : ℝ
  c_pos : 0<c
  κ : ℝ
  κ_pos : 0<κ
  L : NNReal
  C : NNReal
  value : ℝ
  clockColumn : ℝ
  uLip : LipschitzOnWith L u Y
  metricLip : LipschitzOnWith C g K
  buffer : ∀ x∈Y,∀ t,|t-u x|≤tube→(t,x)∈K
  vertical : ∀ q∈K,g q (1,0) (1,0)≤0
  symmetric : ∀ q∈K,∀ a b,g q a b=g q b a
  futureCone : ∀ q∈K,∀ v : ℝ×SpaceModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→g q v (1,0)≤ -(2*κ)
  second : ∀ x∈Y,DifferentiableAt ℝ τ (u x,x)∧|τ (u x,x)|≤value ∧
    |fderiv ℝ τ (u x,x) (1,0)|≤clockColumn ∧
    ∀ v : ℝ×SpaceModel,g (u x,x) v v≤0→g (u x,x) v (1,0)<0→c*‖v‖≤fderiv ℝ τ (u x,x) v
  weak : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict Yplus,
    x∈Y ∧ DifferentiableAt ℝ u x ∧
      ∀ v : ℝ×SpaceModel,g (u x,x) v v≤0→g (u x,x) v (1,0)<0→0≤v.1-fderiv ℝ u x v.2

set_option maxHeartbeats 9500000 in
/-- Shrink only the transverse room of one already written
physical weak height so that its receiving ball, old weak
estimate and true second-clock budget all hold at once.
This is the pointwise receipt to refine before selecting the
finite smooth partition and the shared sinh parameters. -/
theorem actualS1_the_same_native_closed_weak_height_and_true_compact_clock_ball_pay_one_pre_smoothing_room
    (Z : Set SpaceModel) (lo hi u : SpaceModel→ℝ) (x : SpaceModel)
    (X : x∈Z∩{y|lo y≤hi y}) (uC : ContinuousOn u (Z∩{y|lo y≤hi y}))
    (posOpen : IsOpen (Z∩{y|lo y<hi y}))
    (a : ℝ) (a₀ : 0<a)
    (τ : ℝ×SpaceModel→ℝ)
    (g : (ℝ×SpaceModel)→(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    (c κ : ℝ) (c₀ : 0<c) (κ₀ : 0<κ) (C : NNReal) (T B : ℝ) :
    let K := closedBall ((u x,x):ℝ×SpaceModel) a
    LipschitzOnWith C g K →
    (∀ q∈K,ContDiffAt ℝ ∞ τ q∧|τ q|≤T∧|fderiv ℝ τ q (1,0)|≤B∧
      g q (1,0) (1,0)<0 ∧ (∀ v,g q (1,0) v=g q v (1,0)) ∧
      (∀ v : ℝ×SpaceModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→g q v (1,0)≤ -(2*κ)) ∧
      ∀ v : ℝ×SpaceModel,g q v v≤0→g q v (1,0)<0→c*‖v‖≤fderiv ℝ τ q v) →
    (∀ q∈K,∀ v w,g q v w=g q w v) →
    (∃ b>0,ball x b⊆Z∧∃ L : NNReal,
      LipschitzOnWith L u (ball x b∩{y|lo y≤hi y}) ∧
      ∀ᵐ y ∂(volume : Measure SpaceModel).restrict (ball x b∩(Z∩{y|lo y<hi y})),
        DifferentiableAt ℝ u y∧
          ∀ v : ℝ×SpaceModel,g (u y,y) v v≤0→g (u y,y) v (1,0)<0→0≤v.1-fderiv ℝ u y v.2) →
    ∃ b>0,ball x b⊆Z ∧
      Nonempty (ActualS1NativePreSmoothingRoom u τ g
        (ball x b∩(Z∩{y|lo y≤hi y})) (ball x b∩(Z∩{y|lo y<hi y})) K) := by
  intro K metric priced sym weak
  let A := Z∩{y|lo y≤hi y}
  let A' := Z∩{y|lo y<hi y}
  obtain ⟨b,b₀,bZ,L,Lip,AE⟩ := weak
  obtain ⟨d,d₀,tube⟩ :=
    actualS1_the_same_continuous_closed_screen_pays_uniform_positive_vertical_room_inside_its_own_real_clock_ball
      A u x X uC a a₀
  let r := min b d
  let Y := ball x r∩A
  let Y' := ball x r∩A'
  have r₀ : 0<r := lt_min b₀ d₀
  have rb : ball x r⊆ball x b := ball_subset_ball (min_le_left _ _)
  have rd : ball x r⊆ball x d := ball_subset_ball (min_le_right _ _)
  have L' : LipschitzOnWith L u Y := Lip.mono (fun _ Z=>⟨rb Z.1,Z.2.2⟩)
  have tube' : ∀ y∈Y,∀ t,|t-u y|≤a/2→(t,y)∈K := fun y Y=>tube y ⟨rd Y.1,Y.2⟩
  have Y'O : IsOpen Y' := isOpen_ball.inter posOpen
  have ae : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict Y',
      DifferentiableAt ℝ u y∧
        ∀ v : ℝ×SpaceModel,g (u y,y) v v≤0→g (u y,y) v (1,0)<0→0≤v.1-fderiv ℝ u y v.2 :=
    AE.filter_mono (ae_mono (Measure.restrict_mono (inter_subset_inter rb Subset.rfl) le_rfl))
  have A'Y : Y'⊆Y := fun y Z=>⟨Z.1,Z.2.1,(show lo y<hi y from Z.2.2).le⟩
  have ae' : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict Y',
      y∈Y ∧ DifferentiableAt ℝ u y∧
        ∀ v : ℝ×SpaceModel,g (u y,y) v v≤0→g (u y,y) v (1,0)<0→0≤v.1-fderiv ℝ u y v.2 :=
    ((ae_restrict_mem Y'O.measurableSet).mono (fun _ Y=>A'Y Y)).and ae
  have old (y : SpaceModel) (Y : y∈Y) : (u y,y)∈K := tube' y Y (u y)
    (by simpa only [sub_self,abs_zero] using (show 0≤a/2 by positivity))
  let F : ActualS1NativePreSmoothingRoom u τ g Y Y' K :=
    ⟨a/2,by positivity,c,c₀,κ,κ₀,L,C,T,B,L',metric,tube',
      (fun z Z=>(priced z Z).2.2.2.1.le),sym,(fun z Z=>(priced z Z).2.2.2.2.2.1),
      (fun y Y=>by
        have H := priced (u y,y) (old y Y)
        exact ⟨H.1.differentiableAt (by simp),H.2.1,H.2.2.1,H.2.2.2.2.2.2⟩),ae'⟩
  exact ⟨r,r₀,rb.trans bZ,⟨F⟩⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_native_closed_weak_height_and_true_compact_clock_ball_pay_one_pre_smoothing_room
