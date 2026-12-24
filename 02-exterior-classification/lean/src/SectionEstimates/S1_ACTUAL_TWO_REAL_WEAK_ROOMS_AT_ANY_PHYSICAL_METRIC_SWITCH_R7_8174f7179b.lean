import TOD4_TOD5_S1_ACTUAL_THE_FIXED_ORIGINAL_CLOCK_TRANSITION_PRESERVES_THE_FULL_PHYSICAL_METRIC_AND_VERTICAL_COLUMN_R5
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SHORT_FLOW_CLASS_AND_ITS_CLOCK_RECOVER_THE_SAME_RETAINED_OLD_ANCHOR_IN_EVERY_RECEIVING_RECTANGLE
import TOD4_TOD5_S1_ACTUAL_ONE_RAW_CENTERED_TRUE_WEAK_HEIGHT_DELIVERS_A_STRUCTURED_CANONICAL_CONTACT_ROOM_WITH_ITS_EXACT_OLD_ANCHOR_R8

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Same quotient class and first clock are enough to
identify the actual returned labelled point at every
common working height of two genuine weak rooms. -/
theorem actualS1_the_same_short_class_and_true_first_clock_identify_the_returned_label_at_any_common_room_height
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (V P E : Set X) (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A)))
    (W H : ActualS1ShortClosedWeakRoom U φ r A τ id D V P E)
    (y : Quotient (actualS1ShortLocalFlowSetoid U φ r A)) (Y : y∈W.O∩H.O)
    (t : ℝ) (T : t∈W.J∩H.J) :
    W.f t y=H.f t y := by
  let R := actualS1ShortLocalFlowSetoid U φ r A
  let p : U→Quotient R := Quotient.mk R
  have one (B : ActualS1ShortClosedWeakRoom U φ r A τ id D V P E)
      (Y₀ : y∈B.O) (T₀ : t∈B.J) :
      ∃ q : U,q.val=B.f t y∧p q=y∧τ q.val=t := by
    obtain ⟨aU,aQ⟩ := B.repr y Y₀
    obtain ⟨tU,tτ,I,f⟩ := B.motion y Y₀ t T₀
    let a : U := ⟨B.f B.a y,aU⟩
    let q : U := ⟨B.f t y,tU⟩
    have move : p a=p q := Quotient.sound (show R.r a q from ⟨t-B.a,I,f⟩)
    exact ⟨q,rfl,move.symm.trans aQ,tτ⟩
  obtain ⟨w,fw,pw,tw⟩ := one W Y.1 T.1
  obtain ⟨v,fv,pv,tv⟩ := one H Y.2 T.2
  have eq := actualS1_true_short_class_and_clock_separate_the_labelled_source U φ r A τ clk
    (Prod.ext (pw.trans pv.symm) (tw.trans tv.symm))
  exact fw.symm.trans ((congrArg Subtype.val eq).trans fv)

set_option maxHeartbeats 5400000 in
/-- The actual full metric transition at any common height
uses the same two physical weak rooms and the same returned
label. It is not sufficient to compare only their ambient
point at the center: the exact short flow gives the needed
open germ before the derivative is taken. -/
theorem actualS1_two_original_written_weak_height_rooms_share_their_true_physical_metric_on_every_fixed_clock_overlap
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (V : (x : M)→TVec x)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (E P T : Set X) (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A)))
    (e f : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel)
    (W B : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E)
    (X₁ : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (X₂ : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D f B)
    (diff : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source)
    (y : Quotient (actualS1ShortLocalFlowSetoid U φ r A)) (Y : y∈W.O∩B.O)
    (t : ℝ) (Tt : t∈W.J∩B.J) :
    let z := (t,e y)
    let a := e.symm.trans f
    let J := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).prod
      ((fderiv ℝ a z.2).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel))
    J (1,0)=(1,0) ∧ ∀ v, (J v).1=v.1 ∧
      ∀ w,actualS1NativeProductMetric (coordTensor H.g X₁.m) X₁.F z v w=
        actualS1NativeProductMetric (coordTensor H.g X₂.m) X₂.F (t,f y) (J v) (J w) := by
  intro z a J
  obtain ⟨u,uZ,uy⟩ : y∈e.symm '' X₁.Z := X₁.Oread ▸ Y.1
  obtain ⟨v,vZ,vy⟩ : y∈f.symm '' X₂.Z := X₂.Oread ▸ Y.2
  have ys : y∈e.source := uy ▸ e.map_target (X₁.ZE uZ)
  have fs : y∈f.source := vy ▸ f.map_target (X₂.ZE vZ)
  have eu : e y=u := by rw [←uy,e.right_inv (X₁.ZE uZ)]
  have fv : f y=v := by rw [←vy,f.right_inv (X₂.ZE vZ)]
  have es : e y∈a.source := by
    change e y∈(e.symm.trans f).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source ys,show e.symm (e y)∈f.source by rwa [e.left_inv ys]⟩
  have ax : a (e y)=f y := by
    change f (e.symm (e y))=f y
    rw [e.left_inv ys]
  have d : ContDiffAt ℝ ∞ a (e y) := diff.contDiffAt (a.open_source.mem_nhds es)
  have Z₁ : z∈W.J×ˢX₁.Z := ⟨Tt.1,show e y∈X₁.Z by rw [eu]; exact uZ⟩
  have Z₂ : (t,f y)∈B.J×ˢX₂.Z := ⟨Tt.2,show f y∈X₂.Z by rw [fv]; exact vZ⟩
  let p := π (W.f t y)
  let e₁ := extChartAt STModel X₁.m
  let e₂ := extChartAt STModel X₂.m
  have at₁ := X₁.native z Z₁
  have at₂ := X₂.native (t,f y) Z₂
  have hold := actualS1_the_same_short_class_and_true_first_clock_identify_the_returned_label_at_any_common_room_height
    U φ r A τ clk P T E D W B y Y t Tt
  have Fz : X₁.F z=e₁ p := by simpa only [z,p,e₁,e.left_inv ys] using at₁.2.2.1
  have Gz : X₂.F (t,a (e y))=e₂ p := by
    rw [ax]
    simpa only [p,e₂,f.left_inv fs,hold] using at₂.2.2.1
  have ps : p∈e₁.source := by simpa only [z,p,e₁,e.left_inv ys] using at₁.2.2.2.1
  have qs : p∈e₂.source := by simpa only [p,e₂,f.left_inv fs,hold] using at₂.2.2.2.1
  have Gd : DifferentiableAt ℝ X₂.F (z.1,a z.2) := by
    change DifferentiableAt ℝ X₂.F (t,a (e y))
    rw [ax]
    exact at₂.2.1.differentiableAt (by simp)
  have Germ : (fun w : ActualS1NativeProductModel=>X₂.F (w.1,a w.2))=ᶠ[𝓝 z]
      (e₂∘e₁.symm)∘X₁.F := by
    let K := fun w : ActualS1NativeProductModel=>(w.1,a w.2)
    have ac : ContinuousAt a z.2 := d.continuousAt
    have Kc : ContinuousAt K z := continuousAt_fst.prodMk (ac.comp continuousAt_snd)
    have f₂ : K z∈B.J×ˢX₂.Z := by change (t,a (e y))∈_; rw [ax]; exact Z₂
    filter_upwards [(W.Jo.prod X₁.Zo).eventually_mem Z₁,
      Kc.tendsto.eventually ((B.Jo.prod X₂.Zo).eventually_mem f₂),
      continuous_snd.continuousAt.tendsto.eventually (a.open_source.eventually_mem es)] with w C₁ C₂ WW
    let b := e.symm w.2
    have Wb : b∈W.O := X₁.Oread.symm ▸ ⟨w.2,C₁.2,rfl⟩
    have FB : b∈f.source := by
      change w.2∈(e.symm.trans f).source at WW
      rw [OpenPartialHomeomorph.trans_source] at WW
      exact WW.2
    have Bz : f.symm (a w.2)=b := f.left_inv FB
    have Bb : b∈B.O := X₂.Oread.symm ▸ ⟨a w.2,C₂.2,Bz⟩
    have hd := actualS1_the_same_short_class_and_true_first_clock_identify_the_returned_label_at_any_common_room_height
      U φ r A τ clk P T E D W B b ⟨Wb,Bb⟩ w.1 ⟨C₁.1,C₂.1⟩
    have r₁ := X₁.native w C₁
    have r₂ := X₂.native (K w) C₂
    change X₂.F (w.1,a w.2)=e₂ (e₁.symm (X₁.F w))
    rw [r₁.2.2.1,e₁.left_inv r₁.2.2.2.1]
    have E₂ := r₂.2.2.1
    change X₂.F (w.1,a w.2)=e₂ (π (B.f w.1 (f.symm (a w.2)))) at E₂
    rw [Bz] at E₂
    change X₂.F (w.1,a w.2)=e₂ (π (W.f w.1 b))
    rw [hd]
    exact E₂
  have answer := actualS1_fixed_clock_true_physical_switch_transports_the_whole_metric_and_the_same_time_column
    H.g X₁.m X₂.m p ps qs X₁.F X₂.F a z Fz Gz (at₁.2.1.differentiableAt (by simp)) Gd
    (d.differentiableAt (by simp)) Germ
  simpa only [z,ax] using answer

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_short_class_and_true_first_clock_identify_the_returned_label_at_any_common_room_height
#print axioms EMClassification.Tod4.actualS1_two_original_written_weak_height_rooms_share_their_true_physical_metric_on_every_fixed_clock_overlap
