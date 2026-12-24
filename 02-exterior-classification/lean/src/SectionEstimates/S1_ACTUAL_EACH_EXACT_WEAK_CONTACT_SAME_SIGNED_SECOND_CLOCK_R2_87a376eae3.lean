import TOD4_TOD5_S1_ACTUAL_THE_TRUE_RELATIVE_NATIVE_BAND_MOVES_THE_EXACT_CONTACT_LABEL_CONTINUOUSLY_NOT_JUST_ITS_PHYSICAL_PROJECTION_R2
namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 8300000 in
/-- A working ball in the original metric of the weak height can be
read in a single actual copied second-clock chart. This chart gives
a smooth extension of the clock to the open ambient ball, while on
the closed visible base its copied value is forced to be the value
on the real flow arc. No equality is asserted for unrelated copies
or for any artificially chosen external label. -/
theorem _root_.EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_original_weak_contact_pays_one_compact_product_neighborhood_of_its_real_second_clock_chart
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (B : OpenPartialHomeomorph X M) (B₀ : Set X) (BO : IsOpen B₀) (BS : B₀⊆B.source)
    (read : EqOn π B B.source) (m : M) (x : SpaceModel) (XZ : x∈N.Z)
    (XG : N.lo x≤N.hi x)
    (center : let s := W.h∘e.symm; W.f (s x) (e.symm x)∈B₀∧π (W.f (s x) (e.symm x))∈(extChartAt STModel m).source) :
    let s := W.h∘e.symm
    let C := N.Z∩{y|N.lo y≤N.hi y}
    let p := extChartAt STModel N.m
    let b := fun q : (ℝ×SpaceModel)=>p.symm (N.F q)
    let c := fun q : (ℝ×SpaceModel)=>B.symm (b q)
    let Y := (B '' B₀)∩(extChartAt STModel m).source
    IsOpen Y∧∃ a>0,
      let K := closedBall (s x,x) a
      K⊆W.J×ˢN.Z ∧
      (∀ q∈K,b q∈Y∩p.source∧c q∈B₀∧π (c q)=b q∧N.F q=p (b q)) ∧
      ∀ q∈K,q.2∈C→c q=W.f q.1 (e.symm q.2) := by
  intro s C p b c Y
  let q₀ : (ℝ×SpaceModel) := (s x,x)
  let J := W.J×ˢN.Z
  have X : x∈C := ⟨XZ,XG⟩
  have w : e.symm x∈W.O := by rw [N.Oread]; exact ⟨x,XZ,rfl⟩
  have qJ : q₀∈J := ⟨N.heightInClock _ ⟨(N.visible _ w).2.mpr (by
    rw [e.right_inv (N.ZE XZ)]; exact XG),w⟩,XZ⟩
  have JO : IsOpen J := W.Jo.prod N.Zo
  have YB : IsOpen (B '' B₀) := by
    have Q : B '' B₀=B.target∩B.symm ⁻¹' B₀ := by
      ext z
      constructor
      · rintro ⟨q,Q,rfl⟩
        exact ⟨B.map_source (BS Q),by rwa [mem_preimage,B.left_inv (BS Q)]⟩
      · rintro ⟨Z,HZ⟩
        exact ⟨B.symm z,HZ,B.right_inv Z⟩
    rw [Q]
    exact B.continuousOn_symm.isOpen_inter_preimage B.open_target BO
  have YO : IsOpen Y := YB.inter (isOpen_extChartAt_source m)
  have eq (q : (ℝ×SpaceModel)) (Q : q∈J) :
      b q=π (W.f q.1 (e.symm q.2)) ∧ b q∈p.source∧N.F q=p (b q) := by
    have K := (N.native q Q).2.2
    have first : b q=π (W.f q.1 (e.symm q.2)) := by
      change p.symm (N.F q)=_
      rw [K.1,p.left_inv K.2.1]
    exact ⟨first,first.symm ▸ K.2.1,first.symm ▸ K.1⟩
  have qbY : b q₀∈Y := by
    change W.f (s x) (e.symm x)∈B₀∧π (W.f (s x) (e.symm x))∈(extChartAt STModel m).source at center
    rw [(eq _ qJ).1]
    exact ⟨⟨_,center.1,(read (BS center.1)).symm⟩,center.2⟩
  have bc : ContinuousOn b J := by
    apply (continuousOn_extChartAt_symm N.m).comp
    · exact fun q Q=>(N.native q Q).2.1.continuousAt.continuousWithinAt
    · intro q Q
      rw [(eq q Q).2.2]
      exact p.map_source (eq q Q).2.1
  let η := fun q : (ℝ×SpaceModel)=>W.f q.1 (e.symm q.2)
  have ηc : ContinuousOn η (W.J×ˢC) :=
    N.actual_native_relative_band_across_its_own_closed_visible_screen_has_continuous_exact_labels.1
  have near : ∀ᶠ q in 𝓝 q₀,q∈W.J×ˢC→η q∈B₀ :=
    eventually_nhdsWithin_iff.mp ((ηc q₀ ⟨qJ.1,X⟩).tendsto (BO.mem_nhds center.1))
  obtain ⟨d,d₀,dh⟩ := Metric.mem_nhds_iff.mp near
  let Y' := (J∩b ⁻¹' Y)∩ball q₀ d
  have Y'O : IsOpen Y' := (bc.isOpen_inter_preimage JO YO).inter isOpen_ball
  have qY' : q₀∈Y' := ⟨⟨qJ,qbY⟩,mem_ball_self d₀⟩
  obtain ⟨a,a₀,aY⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Y'O.mem_nhds qY')
  refine ⟨YO,a,a₀,fun q Q=>(aY Q).1.1,?_,?_⟩
  · intro q Q
    have qJ' := (aY Q).1.1
    have qb := (aY Q).1.2
    obtain ⟨z,Z,Zq⟩ := qb.1
    have Cq : c q=z := by change B.symm (b q)=z; rw [←Zq,B.left_inv (BS Z)]
    refine ⟨⟨qb,(eq q qJ').2.1⟩,Cq.symm ▸ Z,?_,(eq q qJ').2.2⟩
    rw [Cq,read (BS Z),Zq]
  · intro q Q Z
    have qJ' := (aY Q).1.1
    have n : η q∈B₀ := dh (aY Q).2 ⟨qJ'.1,Z⟩
    change B.symm (b q)=η q
    rw [(eq q qJ').1,show π (η q)=B (η q) from read (BS n),B.left_inv (BS n)]

end
end EMClassification.Tod4
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_original_weak_contact_pays_one_compact_product_neighborhood_of_its_real_second_clock_chart
