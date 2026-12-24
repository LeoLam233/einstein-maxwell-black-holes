import TOD4_TOD5_S1_ACTUAL_ONE_GENUINE_BUFFERED_CONTACT_PAYS_ALL_REAL_RECEIVING_METRIC_AND_SECOND_CLOCK_PRICES_R6
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_LOCAL_SMOOTHING_ROOM_OWNS_ITS_CLOSED_HEIGHT_CLOCK_AND_GENUINE_PRODUCT_PRICES_R2
namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 16000000 in
/-- The native receiving product and the second-clock product
are permitted to be different. Around the very same copied
closed contact, their overlap pays one pre-deformation room
with the actual conormal, full metric symmetry, and literal
clock agreement on every nearby old band point. -/
theorem ActualS1WrittenPhysicalWeakRoom.actual_one_true_clock_received_at_its_same_label_pays_the_entire_presmoothing_room
    (H : ClassificationInput (M:=M) (S:=S)) (V : (q : M)→TVec q) (Q : Set M) (π : M→M)
    (width : ActualS1FirstThickeningPhysicalWidth H Q π V)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    {U : Set Q} {φ : ℝ×Q→Q} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : Q→ℝ}
    {E P T : Set Q} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H (π∘(Subtype.val : Q→M)) V U φ r A τ E P T D e W)
    (Inv : ∀ q∈W.J×ˢN.Z,ContDiffAt ℝ ∞ N.F.symm (N.F q))
    (B : OpenPartialHomeomorph Q M) (B₀ : Set Q) (BO : IsOpen B₀) (BS : B₀⊆B.source)
    (read : EqOn (π∘(Subtype.val : Q→M)) B B.source) (m : M)
    (τ₂ : Q→ℝ) (τS : ContMDiffOn STModel RModel ∞ (τ₂∘B.symm) (B '' B₀))
    (clock : ∀ q∈B₀,∀ v : SpaceTimeModel,
      let p := extChartAt STModel m
      let z := p (π q.val)
      let G := coordTensor H.g m
      let h := H.actualS1AuxiliaryWrittenMetric V m
      chartB h z v v=1→chartB G z v v≤0→chartB G z v (writtenTime V m z)≤0→
        (1/2:ℝ)≤fderiv ℝ (τ₂∘B.symm∘p.symm) z v)
    (x : SpaceModel) (XZ : x∈N.Z) (XG : N.lo x≤N.hi x) :
    let u := W.h∘e.symm
    let C := N.Z∩{y|N.lo y≤N.hi y}
    let D' := N.Z∩{y|N.lo y<N.hi y}
    let w := (((τ₂∘B.symm)∘(extChartAt STModel m).symm)∘H.rechart N.m m)∘N.F
    let g := actualS1NativeProductMetric (coordTensor H.g N.m) N.F
    W.f (u x) (e.symm x)∈B₀ →
    π (W.f (u x) (e.symm x)).val∈(extChartAt STModel m).source →
    (∃ b>0,ball x b⊆N.Z∧∃ L : NNReal,
      LipschitzOnWith L u (ball x b∩{y|N.lo y≤N.hi y})∧
      ∀ᵐ y ∂(volume : Measure SpaceModel).restrict (ball x b∩D'),
        DifferentiableAt ℝ u y∧
        ∀ v : ActualS1NativeProductModel,g (u y,y) v v≤0∧g (u y,y) v (1,0)<0→
          0≤v.1-fderiv ℝ u y v.2) →
    ∃ b>0,∃ a>0,ball x b⊆N.Z ∧
      let K := closedBall (u x,x) a
      K⊆W.J×ˢN.Z ∧
      (∀ q∈K,ContDiffAt ℝ ∞ w q) ∧
      (∀ q∈K,q.2∈C→w q=τ₂ (W.f q.1 (e.symm q.2))) ∧
      Nonempty (ActualS1NativePreSmoothingRoom u w g (ball x b∩C) (ball x b∩D') K) := by
  intro u C D' w g XB XS Weak
  obtain ⟨a,a₀,c,c₀,κ,κ₀,L,T',T'₀,B',B'₀,KO,gLip,same,clockPrice⟩ :=
    actualS1_one_genuine_old_contact_pays_its_same_compact_cone_metric_and_signed_clock_prices
      H V Q π width VS N Inv B B₀ BO BS read m τ₂ τS clock x XZ XG ⟨XB,XS⟩
  let K := closedBall (u x,x) a
  have sym (q : ActualS1NativeProductModel) (_qK : q∈K) (l j : ActualS1NativeProductModel) :
      g q l j=g q j l := by
    rw [show g q l j=chartB (coordTensor H.g N.m) (N.F q) (fderiv ℝ N.F q l) (fderiv ℝ N.F q j) from rfl,
      show g q j l=chartB (coordTensor H.g N.m) (N.F q) (fderiv ℝ N.F q j) (fderiv ℝ N.F q l) from rfl]
    exact chartB_symm H.g H.lorentz N.m _ _ _
  have W' : ∃ b>0,ball x b⊆N.Z∧∃ L : NNReal,
      LipschitzOnWith L u (ball x b∩{y|N.lo y≤N.hi y})∧
      ∀ᵐ y ∂(volume : Measure SpaceModel).restrict (ball x b∩D'),
        DifferentiableAt ℝ u y∧
        ∀ v : ActualS1NativeProductModel,g (u y,y) v v≤0→g (u y,y) v (1,0)<0→
          0≤v.1-fderiv ℝ u y v.2 := by
    obtain ⟨b,b₀,bZ,L,Ls,ea⟩ := Weak
    exact ⟨b,b₀,bZ,L,Ls,ea.mono (fun _ H=>⟨H.1,fun v V L=>H.2 v ⟨V,L⟩⟩)⟩
  obtain ⟨D'O,UC,_,_,_⟩ := N.actual_same_native_closed_height_pays_its_exact_endpoint_bounds_and_nearby_physical_product
  obtain ⟨b,b₀,bZ,pack⟩ :=
    actualS1_the_same_native_closed_weak_height_and_true_compact_clock_ball_pay_one_pre_smoothing_room
      N.Z N.lo N.hi u x ⟨XZ,XG⟩ UC D'O a a₀ w g c κ c₀ κ₀ L T' B' gLip (by simpa only [neg_mul] using clockPrice) sym W'
  exact ⟨b,b₀,a,a₀,bZ,KO,fun q X=>(clockPrice q X).1,same,pack⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1WrittenPhysicalWeakRoom.actual_one_true_clock_received_at_its_same_label_pays_the_entire_presmoothing_room
