import integration_tod3.SpinActualPhysicalSignedLocalLift
import integration_tod3.SpinActualSmoothSimplyConnectedSO3Lift
import integration_tod3.SpinActualNativeQuaternionJets

/-! From a same-metric actual chart overlap, with its actual physical
orientation and simply connected coordinate domain, produce one
genuine smooth lift throughout the full overlap. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

theorem actual_native_spin_matrix_entries_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E→NativeSpinQuaternion) (x : E)
    (H : ContDiffAt ℝ ∞ (fun y=>(Q y).1) x)
    (V : ∀ i,ContDiffAt ℝ ∞ (fun y=>(Q y).2 i) x)
    (a b : Ix3) : ContDiffAt ℝ ∞ (fun y=>nativeSpinQMatrix (Q y) a b) x := by
  have dotC : ContDiffAt ℝ ∞ (fun y=>dot (Q y).2 (Q y).2) x :=
    (((V 0).mul (V 0)).add ((V 1).mul (V 1))).add ((V 2).mul (V 2))
  have crossC : ContDiffAt ℝ ∞ (fun y=>cross3 (Q y).2 (fun k=>(1:SpinRealMatrix) k b) a) x := by
    fin_cases a
    · exact ((V 1).mul contDiffAt_const).sub ((V 2).mul contDiffAt_const)
    · exact ((V 2).mul contDiffAt_const).sub ((V 0).mul contDiffAt_const)
    · exact ((V 0).mul contDiffAt_const).sub ((V 1).mul contDiffAt_const)
  simp only [actual_native_SpinQMatrix_slot_law]
  exact (((((H.pow 2).sub dotC).mul contDiffAt_const).add
    ((contDiffAt_const.mul (V a)).mul (V b))).sub ((contDiffAt_const.mul H).mul crossC))

theorem actual_spin_SO3_smooth_lift_extends_in_its_real_domain
    (U : TopologicalSpace.Opens SpaceModel) [SimplyConnectedSpace U] (b : U)
    (R : SpaceModel→SpinRealMatrix)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>R y i j) U)
    (SO : ∀ x∈(U : Set SpaceModel),(R x).transpose*R x=1 ∧ (R x).det=1) :
    ∃ L : SpaceModel→NativeSpinQuaternion,
      ContDiffOn ℝ ∞ (fun y=>(L y).1) U ∧
      (∀ i,ContDiffOn ℝ ∞ (fun y=>(L y).2 i) U) ∧
      ∀ y∈(U : Set SpaceModel),nativeSpinQNorm (L y)=1 ∧ nativeSpinQMatrix (L y)=R y := by
  classical
  obtain ⟨q,qN,qr⟩ := actual_spin_SO3_field_lifts_on_one_simply_connected_open U b R smooth SO
  let L : SpaceModel→NativeSpinQuaternion := fun y=>if h : y∈(U : Set SpaceModel) then q ⟨y,h⟩ else 0
  have reads (y : SpaceModel) (hy : y∈(U : Set SpaceModel)) : L y=q ⟨y,hy⟩ := dite_eq_left hy
  have germs (x : SpaceModel) (hx : x∈(U : Set SpaceModel)) :
      ∃ Q : SpaceModel→NativeSpinQuaternion,
        ContDiffAt ℝ ∞ (fun y=>(Q y).1) x ∧
        (∀ i,ContDiffAt ℝ ∞ (fun y=>(Q y).2 i) x) ∧ L=ᶠ[𝓝 x] Q := by
    obtain ⟨Q,a,v,G⟩ := qr ⟨x,hx⟩
    refine ⟨Q,a,v,?_⟩
    have mapN : Filter.map (Subtype.val : U→SpaceModel) (𝓝 ⟨x,hx⟩)=𝓝 x :=
      U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq _
    rw [←mapN]
    change (∀ᶠ y : U in 𝓝 (⟨x,hx⟩ : U),L y.val=Q y.val)
    filter_upwards [G] with y eq
    exact (reads y.val y.property).trans eq
  refine ⟨L,?_,?_,?_⟩
  · intro x hx
    obtain ⟨Q,a,_,G⟩ := germs x hx
    exact (a.congr_of_eventuallyEq (G.mono (fun y h=>congrArg Prod.fst h))).contDiffWithinAt
  · intro i x hx
    obtain ⟨Q,_,v,G⟩ := germs x hx
    exact ((v i).congr_of_eventuallyEq (G.mono (fun y h=>congrArg (fun z : NativeSpinQuaternion=>z.2 i) h))).contDiffWithinAt
  · intro y hy
    rw [reads y hy]
    exact qN ⟨y,hy⟩

variable {M : Type*} [TopologicalSpace M]

def ActualSpatialMetricAtlas.spinOverlap (A : ActualSpatialMetricAtlas M) (p q : M) :
    TopologicalSpace.Opens SpaceModel :=
  ⟨(A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source,
    (A.chart p).symm.continuousOn.isOpen_inter_preimage (A.chart p).open_target (A.chart q).open_source⟩

theorem ActualSpatialMetricAtlas.actual_signed_frame_smooth_overlap_rotation
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (p q : M) :
    (∀ i j,ContDiffOn ℝ ∞ (fun w=>A.signedSpinRotation o p q w i j) (A.spinOverlap p q)) ∧
      ∀ w∈(A.spinOverlap p q : Set SpaceModel),
        let R := A.signedSpinRotation o p q w
        R.transpose*R=1 ∧ R.det=1 ∧
          actualPhysicalOrientedSpinCoframe (o.sign q (A.transition p q w)) (A.metric q (A.transition p q w))*
            actualSpatialJacobian (A.transition p q) w=
          R*actualPhysicalOrientedSpinCoframe (o.sign p w) (A.metric p w) := by
  have near (w : SpaceModel) (hw : w∈(A.spinOverlap p q : Set SpaceModel)) :=
    A.actual_local_signed_spin_lift o unit sym pos diff p q w hw.1 hw.2
  constructor
  · intro i j w hw
    obtain ⟨L,H,V,G⟩ := near w hw
    have C := actual_native_spin_matrix_entries_smooth L w H V i j
    exact (C.congr_of_eventuallyEq (G.mono (fun y hy=>congrArg (fun Q : SpinRealMatrix=>Q i j) hy.2.1.symm))).contDiffWithinAt
  · intro w hw
    obtain ⟨L,_,_,G⟩ := near w hw
    obtain ⟨N,R,F⟩ := G.self_of_nhds
    refine ⟨?_,?_,?_⟩
    · rw [←R,actual_c30r_spin_quaternion_matrix_real_frame,N,one_pow,one_smul]
    · rw [←R,actual_c30r_spin_quaternion_matrix_det,N,one_pow]
    · rw [←R]
      exact F

theorem ActualSpatialMetricAtlas.actual_signed_lift_on_real_simply_connected_overlap
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (p q : M) [SimplyConnectedSpace (A.spinOverlap p q)] (b : A.spinOverlap p q) :
    ∃ L : SpaceModel→NativeSpinQuaternion,ContDiffOn ℝ ∞ (fun w=>(L w).1) (A.spinOverlap p q) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w=>(L w).2 i) (A.spinOverlap p q)) ∧
      ∀ w∈(A.spinOverlap p q : Set SpaceModel),nativeSpinQNorm (L w)=1 ∧
        actualPhysicalOrientedSpinCoframe (o.sign q (A.transition p q w)) (A.metric q (A.transition p q w))*
          actualSpatialJacobian (A.transition p q) w=
        nativeSpinQMatrix (L w)*actualPhysicalOrientedSpinCoframe (o.sign p w) (A.metric p w) := by
  obtain ⟨R,H⟩ := A.actual_signed_frame_smooth_overlap_rotation o unit sym pos diff p q
  obtain ⟨L,S,V,U⟩ := actual_spin_SO3_smooth_lift_extends_in_its_real_domain (A.spinOverlap p q)
    b (A.signedSpinRotation o p q) R (fun y hy=>⟨(H y hy).1,(H y hy).2.1⟩)
  refine ⟨L,S,V,?_⟩
  intro w hw
  have F := (H w hw).2.2
  rw [←(U w hw).2] at F
  exact ⟨(U w hw).1,F⟩

#print axioms actual_native_spin_matrix_entries_smooth
#print axioms actual_spin_SO3_smooth_lift_extends_in_its_real_domain
#print axioms ActualSpatialMetricAtlas.actual_signed_lift_on_real_simply_connected_overlap
end
end EMClassification.Tod3.SpinClifford
