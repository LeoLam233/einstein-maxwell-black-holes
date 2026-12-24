import TOD4_TOD5_S1_ACTUAL_THE_SAME_APPROXIMANT_PAYS_A_FULL_CONORMAL_MARGIN_IN_EVERY_ACTIVE_TRUE_RECEIVING_SHORT_ROOM_R3
import TOD4_TOD5_S1_ACTUAL_COMPACT_SUBTYPE_PARTITION_WEIGHTS_HAVE_EXACT_CLOSED_SUPPORT_IN_THE_ORIGINAL_SHORT_QUOTIENT_R2
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_LOCAL_SMOOTHING_ROOM_OWNS_ITS_CLOSED_HEIGHT_CLOCK_AND_GENUINE_PRODUCT_PRICES_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 15600000 in
/-- The old physical donor and receiver clocks need not have
the same local width. Their true half-tube spare, on the common
deformed scalar, puts every sufficiently close donor's graph
in both clocks. On its genuine closed active support the
smoother then pays one receiver cone price. Neither premise
nor conclusion compares unrelated label projections. -/
theorem actualS1_a_genuine_pair_of_original_priced_native_rooms_receives_the_same_approximation_on_its_active_closed_support
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (V : (x : M)→TVec x)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (E P T : Set X) (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A)))
    (e f : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel)
    (W B : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E)
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (R : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D f B)
    (Kr Kd : Set SpaceModel) (Kc : IsCompact Kr) (Kt : Kr⊆e.target) (Dt : Kd⊆f.target)
    (KO : e.symm '' Kr⊆W.O) (DO : f.symm '' Kd⊆B.O)
    (χ v₀ : Quotient (actualS1ShortLocalFlowSetoid U φ r A)→ℝ)
    (supportSource : tsupport χ⊆f.source)
    (supportTarget : tsupport χ∩(e.symm '' Kr)⊆f.symm '' Kd)
    (aD : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source)
    (bD : ContDiffOn ℝ ∞ (e.symm.trans f).symm (e.symm.trans f).target)
    (yr yd vr vd : Set SpaceModel) (Qr Qd : Set ActualS1NativeProductModel)
    (τr τd : ActualS1NativeProductModel→ℝ)
    (KrY : Kr⊆yr) (KdY : Kd⊆yd) (QrJ : Qr⊆W.J×ˢN.Z) (QdJ : Qd⊆B.J×ˢR.Z)
    (Pr : ActualS1NativePreSmoothingRoom (W.h∘e.symm) τr
      (actualS1NativeProductMetric (coordTensor H.g N.m) N.F) yr vr Qr)
    (Pd : ActualS1NativePreSmoothingRoom (B.h∘f.symm) τd
      (actualS1NativeProductMetric (coordTensor H.g R.m) R.F) yd vd Qd)
    (movedr : ∀ x∈Kr,|v₀ (e.symm x)-W.h (e.symm x)|≤Pr.tube/2)
    (movedd : ∀ x∈Kd,|v₀ (f.symm x)-B.h (f.symm x)|≤Pd.tube/2)
    (m : ℝ) (m₀ : 0<m) :
    let g := actualS1NativeProductMetric (coordTensor H.g N.m) N.F
    let k := actualS1NativeProductMetric (coordTensor H.g R.m) R.F
    ∃ a>0,∃ μ>0,∀ δ∈Ioc (0:ℝ) a,∀ h : SpaceModel→ℝ,
      (∀ y∈Kd,DifferentiableAt ℝ h y∧|h y-v₀ (f.symm y)|≤δ∧
        ∀ v : ActualS1NativeProductModel,‖v‖=1→k (h y,y) v v≤0→k (h y,y) v (1,0)≤0→
          m≤v.1-fderiv ℝ h y v.2) →
      ∀ x∈Kr,e.symm x∈tsupport χ →
        let u := (h∘f)∘e.symm
        DifferentiableAt ℝ u x∧|u x-v₀ (e.symm x)|≤δ∧(u x,x)∈Qr∧
        ∀ v : ActualS1NativeProductModel,g (u x,x) v v≤0→g (u x,x) v (1,0)<0→
          μ*‖v‖≤v.1-fderiv ℝ u x v.2 := by
  intro g k
  let a := e.symm.trans f
  let s := min (Pr.tube/2) (Pd.tube/2)
  have s₀ : 0<s := lt_min (half_pos Pr.tube_pos) (half_pos Pd.tube_pos)
  obtain ⟨μ,μ₀,trans⟩ :=
    actualS1_the_active_receiving_overlap_pays_one_margin_before_any_original_smoothing_approximation_is_chosen
      H π V U φ r A τ clk E P T D e f W B N R χ Kr Kc Kt supportSource aD bD m m₀
  refine ⟨s,s₀,μ,μ₀,?_⟩
  intro δ δS h price
  let u := (h∘f)∘e.symm
  have reads (x : SpaceModel) (X : x∈Kr) (S' : e.symm x∈tsupport χ) :
      a x∈Kd∧a.symm (a x)=x∧f.symm (a x)=e.symm x∧x∈a.source := by
    obtain ⟨y,Y,hy⟩ := supportTarget ⟨S',x,X,rfl⟩
    have j : a x=y := by change f (e.symm x)=y; rw [←hy,f.right_inv (Dt Y)]
    have E' : x∈a.source := by
      change x∈(e.symm.trans f).source
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨Kt X,supportSource S'⟩
    exact ⟨j.symm ▸ Y,a.left_inv E',by rw [j,hy],E'⟩
  have localr (x : SpaceModel) (X : x∈Kr) (S' : e.symm x∈tsupport χ) :
      (u x,x)∈Qr ∧ (h (a x),a x)∈Qd := by
    obtain ⟨H,_,L,_⟩ := reads x X S'
    have D' := (price _ H).2.1
    rw [L] at D'
    have r₁ := δS.2.trans (min_le_left (Pr.tube/2) (Pd.tube/2))
    have r₂ := δS.2.trans (min_le_right (Pr.tube/2) (Pd.tube/2))
    refine ⟨Pr.buffer x (KrY X) (u x) ?_,Pd.buffer _ (KdY H) _ ?_⟩
    · change |h (a x)-W.h (e.symm x)|≤Pr.tube
      refine (abs_sub_le _ (v₀ (e.symm x)) _).trans ?_
      linarith only [D',r₁,movedr x X]
    · change |h (a x)-B.h (f.symm (a x))|≤Pd.tube
      refine (abs_sub_le _ (v₀ (e.symm x)) _).trans ?_
      rw [L]
      have base := movedd _ H
      rw [L] at base
      linarith only [D',r₂,base]
  have domain : ∀ x∈Kr∩tsupport (χ∘e.symm),
      e.symm x∈W.O∩B.O∧h (a x)∈W.J∩B.J := by
    intro x X
    have S' := actualS1_the_true_chart_inverse_preserves_active_closed_partition_support_inside_its_target
      e χ x (Kt X.1) X.2
    obtain ⟨Y,_,L,_⟩ := reads x X.1 S'
    have Bm := DO ⟨a x,Y,L⟩
    obtain ⟨R',D'⟩ := localr x X.1 S'
    exact ⟨⟨KO ⟨x,X.1,rfl⟩,Bm⟩,⟨(QrJ R').1,(QdJ D').1⟩⟩
  have readDonor : ∀ x∈Kr∩tsupport (χ∘e.symm),
      DifferentiableAt ℝ h (a x)∧∀ v : ActualS1NativeProductModel,‖v‖=1→
        k (h (a x),a x) v v≤0→k (h (a x),a x) v (1,0)≤0→
        m≤v.1-fderiv ℝ h (a x) v.2 := by
    intro x X
    have S' := actualS1_the_true_chart_inverse_preserves_active_closed_partition_support_inside_its_target
      e χ x (Kt X.1) X.2
    have p := price _ (reads x X.1 S').1
    exact ⟨p.1,p.2.2⟩
  have native := trans h u domain (fun _ _=>Filter.EventuallyEq.rfl) readDonor
  intro x X S' u'
  obtain ⟨Y,_,L,A'⟩ := reads x X S'
  have hD := (price _ Y).1
  have nD := (aD.contDiffAt (a.open_source.mem_nhds A')).differentiableAt (by simp)
  have err := (price _ Y).2.1
  rw [L] at err
  have sup := actualS1_a_true_receiving_chart_writes_every_active_ambient_partition_weight_at_its_local_inverse
    e χ (e.symm x) (e.map_target (Kt X)) S'
  rw [e.right_inv (Kt X)] at sup
  exact ⟨hD.comp x nD,err,(localr x X S').1,native x ⟨X,sup⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_a_genuine_pair_of_original_priced_native_rooms_receives_the_same_approximation_on_its_active_closed_support
