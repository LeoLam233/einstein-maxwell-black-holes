import TOD4_TOD5_S1_ACTUAL_THE_FINITE_ACTUAL_DONOR_AND_RECEIVER_RECEIPTS_ASSEMBLE_ONE_SMOOTH_STRICT_TRANSVERSE_HEIGHT
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_RESTRICTED_ATLAS_WIRING_PAYS_THE_SMOOTH_DONOR_AND_THE_COMPACT_PARTITION_DERIVATIVE_R2
import TOD4_TOD5_S1_ACTUAL_THE_TWO_TRUE_DONOR_AND_RECEIVER_PACKS_PAY_A_COMMON_CLOCK_WINDOW_AND_AN_ACTIVE_SMOOTHED_MARGIN_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped ContDiff Manifold Topology BigOperators
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A single fixed native receiving atlas, with its true donor and
partition data. The actual blended height is returned in that atlas. -/
def ActualS1FittedPhysicalSmoothBlendContract
    {H : ClassificationInput (M:=M) (S:=S)} (π : X→M) (V : (x : M)→TVec x)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (T : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (E P F : Set X) (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r T))) : Prop :=
    let Q := Quotient (actualS1ShortLocalFlowSetoid U φ r T)
    ∀ (O : Set Q) [ChartedSpace SpaceModel O] [IsManifold CutModel ∞ O]
      {I : Type*} (J : Finset I) (N A : Set O) (_NO : IsOpen N) (_AN : A⊆N)
      (e : I→OpenPartialHomeomorph Q SpaceModel) (er : I→OpenPartialHomeomorph O SpaceModel)
      (_native : ∀ i,er i∈atlas SpaceModel O∧(er i).source=(Subtype.val : O→Q) ⁻¹' (e i).source∧
        (∀ z : O,er i z=e i z.val)∧(e i).source⊆O)
      (_trans : ∀ i j,ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source)
      (W : ∀ _i : I,ActualS1ShortClosedWeakRoom U φ r T τ id D P F E)
      (R : ∀ i,ActualS1WrittenPhysicalWeakRoom H π V U φ r T τ E P F D (e i) (W i))
      (Q₀ : I→Set ActualS1NativeProductModel) (Y S₀ Kt Kr : I→Set SpaceModel)
      (c : I→ActualS1NativeProductModel→ℝ),
      let u := fun i : I=>(W i).h∘(e i).symm
      let g := fun i : I=>actualS1NativeProductMetric (coordTensor H.g (R i).m) (R i).F
      ∀ (Price : ∀ i,ActualS1NativePreSmoothingRoom (u i) (c i) (g i) (Y i) (S₀ i) (Q₀ i))
        (_QJ : ∀ i,Q₀ i⊆(W i).J×ˢ(R i).Z)
        (_KT : ∀ i,Kt i⊆(e i).target) (_KR : ∀ i,Kr i⊆(e i).target) (_KC : ∀ i,IsCompact (Kr i))
        (_YW : ∀ i,(e i).symm '' Kr i⊆(W i).O) (_TW : ∀ i,(e i).symm '' Kt i⊆(W i).O)
        (_KY : ∀ i,Kr i⊆Y i) (_TY : ∀ i,Kt i⊆Y i)
        (_KN : ∀ i,MapsTo (er i).symm (Kr i) N)
        (θ : I→O→ℝ) (_Mass : ∀ y∈N,∑ i∈J,θ i y=1) (_Pos : ∀ y∈N,∀ i∈J,0≤θ i y)
        (_θS : ∀ i∈J,ContMDiffOn CutModel RModel ∞ (θ i) N)
        (_θK : ∀ i,HasCompactSupport (θ i))
        (_θt : ∀ i,((Subtype.val : O→Q) '' tsupport (θ i))⊆(e i).source)
        (_θpair : ∀ i j,((Subtype.val : O→Q) '' tsupport (θ i))∩((e j).symm '' Kr j)⊆
          (e i).symm '' Kt i)
        (f : O→ℝ) (f₀ : Q→ℝ) (_same : ∀ z : O,f₀ z.val=f z)
        (_baseR : ∀ i x,x∈Kr i→|f₀ ((e i).symm x)-u i x|≤(Price i).tube/2)
        (_baseD : ∀ i x,x∈Kt i→|f₀ ((e i).symm x)-u i x|≤(Price i).tube/2)
        (m : ℝ) (_m₀ : 0<m),
        (∀ i∈J,∀ δ>0,∃ h : SpaceModel→ℝ,
          (∀ z∈N,z∈tsupport (θ i)→ContDiffAt ℝ ∞ h (e i z.val))∧
          (∀ z∈A,z∈tsupport (θ i)→h (e i z.val)=f z)∧
          ∀ y∈Kt i,DifferentiableAt ℝ h y∧|h y-f₀ ((e i).symm y)|≤δ∧
            ∀ v : ActualS1NativeProductModel,‖v‖=1→g i (h y,y) v v≤0→g i (h y,y) v (1,0)≤0→
              m≤v.1-fderiv ℝ h y v.2)→
        ∃ μ>0,∀ a>0,∃ h : O→ℝ,ContMDiffOn CutModel RModel ∞ h N∧EqOn h f A∧
          ∀ i∈J,∀ z∈Kr i,
            let h' := h∘(er i).symm
            |h' z-f ((er i).symm z)|≤a∧(h' z,z)∈Q₀ i∧
            ∀ v : ActualS1NativeProductModel,‖v‖=1→g i (h' z,z) v v≤0→g i (h' z,z) v (1,0)≤0→
              μ≤v.1-fderiv ℝ h' z v.2

set_option maxHeartbeats 42000000 in
/-- Glue native approximants of one original moved height. The
approximants are obtained in their own physical charts. All
overlap prices, partition derivative prices, and receiving
buffers are then produced by the same writers; none is requested
again as a separate assumption on an ambient preselected blend.
Exact old donors need only be smooth where their actual weights
are active. Their equality on the real fixed shelf is retained. -/
theorem actualS1_one_finite_true_native_approximation_family_supplies_its_own_fitted_physical_smooth_blend
    {H : ClassificationInput (M:=M) (S:=S)} (π : X→M) (V : (x : M)→TVec x)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (T : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (E P F : Set X) (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r T)))
    (QT : T2Space (Quotient (actualS1ShortLocalFlowSetoid U φ r T))) :    ActualS1FittedPhysicalSmoothBlendContract (H:=H) π V U φ r T τ E P F D := by
  unfold ActualS1FittedPhysicalSmoothBlendContract
  classical
  intro Q O QChart QMan I J N A NO AN e er native trans W R Q₀ Y S₀ Kt Kr c u g Price QJ KT KR KC YW TW KY TY KN
    θ Mass Pos θS θK θt θpair f f₀ same baseR baseD m m₀ stock
  let _ : T2Space Q := QT
  let _ : ChartedSpace SpaceModel O := QChart
  let _ : IsManifold CutModel ∞ O := QMan
  have src (i : I) : (er i).source⊆(Subtype.val : O→Q) ⁻¹' (e i).source := le_of_eq (native i).2.1
  have rEq (i : I) (x : SpaceModel) (X : x∈(er i).target) :
      (e i).symm x=((er i).symm x).val := by
    have hx := (er i).map_target X
    calc
      (e i).symm x=(e i).symm (er i ((er i).symm x)) := congrArg (e i).symm ((er i).right_inv X).symm
      _=(e i).symm (e i ((er i).symm x).val) := congrArg (e i).symm ((native i).2.2.1 _)
      _=((er i).symm x).val := (e i).left_inv (src i hx)
  have tgt (i : I) : (e i).target⊆(er i).target := by
    intro z Z
    have E':=(e i).map_target Z
    let z' : O := ⟨(e i).symm z,(native i).2.2.2 E'⟩
    have J' : z'∈(er i).source := by rw [(native i).2.1]; exact E'
    have h : er i z'=z := ((native i).2.2.1 _).trans ((e i).right_inv Z)
    exact h ▸ (er i).map_source J'
  have kT (i : I) : Kr i⊆(er i).target := (KR i).trans (tgt i)
  have rBase (i : I) (x : SpaceModel) (X : x∈Kr i) :
      f₀ ((e i).symm x)=f ((er i).symm x) := by
    rw [rEq i x (kT i X),same]
  choose ψ ψrestrict ψclosed using
    (fun i=>actualS1_compact_native_partition_zero_extension_has_exactly_the_same_original_closed_support
      O (θ i) (θK i))
  have θsrc (i : I) : tsupport (ψ i)⊆(e i).source := (ψclosed i).symm ▸ θt i
  have θrecv (i j : I) : tsupport (ψ i)∩((e j).symm '' Kr j)⊆(e i).symm '' Kt i := by
    rw [ψclosed i]
    exact θpair i j
  have active (i j : I) (x : SpaceModel) (X : x∈Kr j) (S : (er j).symm x∈tsupport (θ i)) :
      (e j).symm x∈tsupport (ψ i) := by
    rw [ψclosed i,rEq j x (kT j X)]
    exact ⟨(er j).symm x,S,rfl⟩
  have shape (j : I) :=
    actualS1_one_true_restricted_receiving_atlas_chart_pays_a_compact_full_derivative_for_its_actual_partition
      (er j) (native j).1 N NO (Kr j) (KC j) (kT j) (KN j) J θ θS
  choose vcap vcap₀ pay using (fun j=>(shape j).2)
  have receive (i : I) :=
    actualS1_one_old_priced_physical_room_owns_its_new_blend_price_at_the_same_moved_graph
      N f (er i) (Kr i) (Y i) (S₀ i) (kT i) (KN i) (KY i) (u i) (c i) (g i) (Q₀ i)
      (Price i) (fun x X=>(rBase i x X) ▸ baseR i x X) m (vcap i) m₀ (vcap₀ i)
  choose Wg fw fK fg fQ fTube fMargin fwCap fMetric fOrientation using receive
  let Prepared (i : I) (δ : ℝ) (h : O→ℝ) : Prop :=
    ∃ h₀ : SpaceModel→ℝ,(∀ y : O,h y=h₀ (e i y.val)) ∧
      ∀ y∈Kt i,DifferentiableAt ℝ h₀ y∧|h₀ y-f₀ ((e i).symm y)|≤δ∧
        ∀ v : ActualS1NativeProductModel,‖v‖=1→g i (h₀ y,y) v v≤0→g i (h₀ y,y) v (1,0)≤0→
          m≤v.1-fderiv ℝ h₀ y v.2
  have good (i : I) (I' : i∈J) (δ : ℝ) (δ₀ : 0<δ) :
      ∃ h : O→ℝ,(∀ y∈N,y∈tsupport (θ i)→ContMDiffAt CutModel RModel ∞ h y)∧
        (∀ y∈A,y∈tsupport (θ i)→h y=f y) ∧ Prepared i δ h := by
    obtain ⟨h,Smooth,Exact,receipt⟩ := stock i I' δ δ₀
    refine ⟨fun y=>h (e i y.val),?_,Exact,⟨h,fun _=>rfl,receipt⟩⟩
    intro y Y V'
    apply actualS1_one_true_donor_on_the_restricted_native_writer_is_smooth_at_every_actual_active_point
      O (e i) (er i) (native i).1 (native i).2.2.1 h y
    · rw [(native i).2.1]
      exact θt i ⟨y,V',rfl⟩
    · exact Smooth y Y V'
  have pairs' (i j : I) :=
    actualS1_a_genuine_pair_of_original_priced_native_rooms_receives_the_same_approximation_on_its_active_closed_support
      H π V U φ r T τ clk E P F D (e j) (e i) (W j) (W i) (R j) (R i)
      (Kr j) (Kt i) (KC j) (KR j) (KT i) (YW j) (TW i) (ψ i) f₀
      (θsrc i) (θrecv i j) (trans j i) (trans i j)
      (Y j) (Y i) (S₀ j) (S₀ i) (Q₀ j) (Q₀ i) (c j) (c i)
      (KY j) (TY i) (QJ j) (QJ i) (Price j) (Price i) (baseR j) (baseD i) m m₀
  have pp (i j : I) (_I : i∈J) (_J : j∈J) :
      ∃ a>0,∃ b>0,∀ δ∈Ioc (0:ℝ) a,∀ h : O→ℝ,Prepared i δ h→
        ∀ x∈(Wg j).K,(Wg j).e.symm x∈tsupport (θ i)→
          DifferentiableAt ℝ (h∘(Wg j).e.symm) x∧
          |h ((Wg j).e.symm x)-f ((Wg j).e.symm x)|≤δ∧
          ∀ v : ActualS1BlendProduct,
            (Wg j).g (h ((Wg j).e.symm x),x) v v≤0→
            (Wg j).g (h ((Wg j).e.symm x),x) v (1,0)<0→
              b*‖v‖≤v.1-fderiv ℝ (h∘(Wg j).e.symm) x v.2 := by
    obtain ⟨a,ap,b,bp,receipt⟩ := pairs' i j
    refine ⟨a,ap,b,bp,?_⟩
    rw [fw j,fK j,fg j]
    intro δ δa h H x X Act
    obtain ⟨h₀,trace,hd⟩ := H
    let H₀ := h₀∘e i
    obtain ⟨dd,value,_,form⟩ := receipt δ δa h₀ hd x X (active i j x X Act)
    have R' :=
      actualS1_the_atlas_restriction_inherits_the_exact_original_written_germ_and_derivative O (e j) (er j)
        (src j) (fun y _=>(native j).2.2.1 y) h H₀ trace x (kT j X)
    have P : H₀ ((e j).symm x)=h ((er j).symm x) := by rw [R'.1]; exact (trace _).symm
    have Dd : DifferentiableAt ℝ (h∘(er j).symm) x := R'.2.2.2 (by simpa only [H₀,Function.comp_assoc] using dd)
    have E' : f₀ ((e j).symm x)=f ((er j).symm x) := rBase j x X
    change |H₀ ((e j).symm x)-f₀ ((e j).symm x)|≤δ at value
    have derivative : fderiv ℝ (h∘(er j).symm) x=fderiv ℝ ((h₀∘e i)∘(e j).symm) x := R'.2.2.1
    refine ⟨Dd,by rwa [P,E'] at value,?_⟩
    intro v Vq Vt
    rw [derivative]
    have eP : ((h₀∘e i)∘(e j).symm) x = h ((er j).symm x) := P
    exact form v (eP.symm ▸ Vq) (eP.symm ▸ Vt)
  have weightD (j : I) (J' : j∈J) :
      ∀ x∈(Wg j).K,∀ i∈J,DifferentiableAt ℝ (θ i∘(Wg j).e.symm) x := by
    rw [fK j,fw j]
    exact (shape j).1
  have weightL (j : I) (J' : j∈J) :
      ∀ x∈(Wg j).K,∀ v : SpaceModel,
        (∑ i∈J,|fderiv ℝ (θ i∘(Wg j).e.symm) x v|)≤(Wg j).price.weights*‖v‖ := by
    rw [fK j,fw j,fwCap j]
    exact pay j
  obtain ⟨μ,μ₀,blend⟩ :=
    actualS1_the_genuine_finite_donor_prices_alone_assemble_one_smooth_transverse_height_with_its_actual_receiving_cones
      N A NO AN J J θ f Wg Mass Pos θS weightD weightL Prepared good (fun i hi j hj=>pp i j hi hj)
  refine ⟨μ,μ₀,?_⟩
  intro a A'
  obtain ⟨h,H,S,record⟩ := blend a A'
  refine ⟨h,H,S,?_⟩
  intro i I'
  have p := record i I'
  rwa [fK i,fw i,fQ i,fg i] at p

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_finite_true_native_approximation_family_supplies_its_own_fitted_physical_smooth_blend
