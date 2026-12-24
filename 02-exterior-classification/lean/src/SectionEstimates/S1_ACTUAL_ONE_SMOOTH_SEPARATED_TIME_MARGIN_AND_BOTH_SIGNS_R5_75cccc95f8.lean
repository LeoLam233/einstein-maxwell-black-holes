import TOD4_TOD5_S1_ACTUAL_FINITE_NATIVE_SEPARATED_RADIAL_MEANS_GLUE_ONE_TRUE_SMOOTH_VALUE_R3
import TOD4_TOD5_S1_ACTUAL_ALL_ORIGINAL_CAUSAL_LAUNCHES_IN_ONE_BRANCH_HAVE_A_COMMON_DISPLACED_WIDER_ROOM_R2
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_RADIAL_ROOM_HAS_STRICT_DUAL_MARGIN_IN_EVERY_CAUSAL_DIRECTION_R5
import TOD4_TOD5_S1_ACTUAL_TRUE_NORMALIZED_PHYSICAL_RADIAL_MEAN_RETAINS_A_SIGN_ON_THE_SAME_SOURCE_BAND

open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X ι : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3500000 in
/-- One function on the true separated compact cover, using
one common radial profile, has the required original temporal
margin and the original signs on two compact marked bands.
The growth law is for actual lifted wider paths in the source. -/
theorem ClassificationInput.actualS1_real_separated_smoothing_keeps_half_causal_margin_and_both_old_signs
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (ε : ℝ) (ε0 : 0<ε)
    (O : Set M) (Oo : IsOpen O) (KT : ∀ y∈O,H.g y (V y) (V y)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (π : X→M) (πc : Continuous π) (J : Finset ι)
    (E : ι→OpenPartialHomeomorph X M) (EP : ∀ i∈J,EqOn π (E i) (E i).source)
    (p : ι→M) (R : (i : ι)→ActualS1AuxiliaryBorelRoom H V O (p i)) (U : ι→Set X)
    (Uo : ∀ i∈J,IsOpen (U i)) (Uc : ∀ i∈J,IsCompact (closure (U i)))
    (UR : ∀ i∈J,closure (U i)⊆(E i).source∩π ⁻¹' (R i).ambient)
    (Q : Set X) (EQ : ∀ i∈J,(E i).source⊆Q) (QO : MapsTo π Q O)
    (h : Q→ℝ) (hs : LowerSemicontinuous h) (D : ℝ) (D0 : 0≤D) (bound : ∀ x,0≤h x ∧ h x≤D)
    (growth : ∀ a b : Q,∀ l,ActualS1LiftedNativeWiderPath H V ε π Q a.val b.val l→h a+l≤h b)
    (F P AF AP : Set X)
    (Fo : IsOpen F) (Po : IsOpen P) (Fc : IsCompact AF) (Pc : IsCompact AP)
    (FF : AF⊆F) (PP : AP⊆P) (B C : ℝ) (BC : B<C)
    (fpos : ∀ x : Q,x.val∈F→C≤h x) (pneg : ∀ x : Q,x.val∈P→h x≤B) :
    ∃ τ : X→ℝ,
      (∀ i∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(E i).symm) ((E i) '' U i)) ∧
      (∀ i∈J,∀ x∈U i,∀ u : SpaceTimeModel,
        let e := extChartAt STModel (p i)
        let z := e (π x)
        let g := H.actualS1AuxiliaryWrittenMetric V (p i)
        let g₁ := coordTensor H.g (p i)
        chartB g z u u=1 → chartB g₁ z u u≤0 →
        chartB g₁ z u (writtenTime V (p i) z)≤0 →
        (1/2:ℝ)≤fderiv ℝ (τ∘(E i).symm∘e.symm) z u) ∧
      (∀ i∈J,∀ x∈U i∩AF,0<τ x) ∧ (∀ i∈J,∀ x∈U i∩AP,τ x<0) := by
  classical
  let e (i : ι) := extChartAt STModel (p i)
  let L (i : ι) := e i '' (π '' closure (U i))
  have eS (i : ι) (I : i∈J) : π '' closure (U i)⊆(e i).source := by
    rintro _ ⟨x,X,rfl⟩
    exact (UR i I X).2.1
  have Lc (i : ι) (I : i∈J) : IsCompact (L i) :=
    ((Uc i I).image πc).image_of_continuousOn ((continuousOn_extChartAt (p i)).mono (eS i I))
  have LK (i : ι) (I : i∈J) : L i⊆(R i).K := by
    rintro _ ⟨_,⟨x,X,rfl⟩,rfl⟩
    exact (R i).UK (UR i I X).2.2
  have LY (i : ι) (I : i∈J) : MapsTo (e i).symm (L i) (E i).target := by
    rintro _ ⟨_,⟨x,X,rfl⟩,rfl⟩
    rw [(e i).left_inv (UR i I X).2.1,EP i I (UR i I X).1]
    exact (E i).map_source (UR i I X).1
  have EO (i : ι) (I : i∈J) : (E i).target⊆O := by
    intro y Y
    have Z := (E i).map_target Y
    have T : π ((E i).symm y)=y := (EP i I Z).trans ((E i).right_inv Y)
    exact T ▸ QO (EQ i I Z)
  let g (i : ι) := H.actualS1AuxiliaryWrittenMetric V (p i)
  let g₁ (i : ι) := coordTensor H.g (p i)
  let W (i : ι) := writtenTime V (p i)
  let A (i : ι) := H.actualS1NativeOpenWiderPhysicalPhase V ε (p i) (E i).target
  let ok (i : ι) (r : ℝ) :=
    ∀ z∈L i,∀ u : SpaceTimeModel,chartB (g i) z u u=1→chartB (g₁ i) z u u≤0→
      chartB (g₁ i) z u (W i z)≤0→∀ v : SpaceTimeModel,‖v‖≤r→
        (z,v)∈(R i).A.domain∧
        let s := actualS1TemporalExpDisplacedPhase (g i) (R i).A.exp ((z,u),v)
        s∈A i∧(1/4:ℝ)<H.originalAuxiliaryNullMetric V (p i) s.1 s.2 s.2
  let mark (i : ι) (K' F' : Set X) (r : ℝ) :=
    ∀ x∈closure (U i)∩K',∀ v : SpaceTimeModel,‖v‖≤r→
      let y := (e i).symm ((R i).A.exp (e i (π x),v))
      (e i (π x),v)∈(R i).A.domain ∧ y∈(E i).target ∧ (E i).symm y∈F'
  have radius (i : ι) (I : i∈J) : ∃ r>0,ok i r∧mark i AF F r∧mark i AP P r := by
    obtain ⟨r,r0,rr⟩ := H.actualS1_every_causal_unit_launch_in_a_true_closed_branch_buffer_has_one_displaced_wider_radius
      V O (E i).target Oo (E i).open_target (EO i I) KT VS (p i) (R i) (L i) (Lc i I) (LK i I) (LY i I) ε ε0
    obtain ⟨f,f0,ff⟩ := H.actualS1_true_displacements_over_compact_sign_markers_stay_in_their_own_source_band
      V O Oo KT VS (p i) (R i) π πc (E i) (EP i I)
      (closure (U i)∩AF) F (Fc.inter_left isClosed_closure) Fo (inter_subset_right.trans FF)
      (inter_subset_left.trans (UR i I))
    obtain ⟨q,q0,qq⟩ := H.actualS1_true_displacements_over_compact_sign_markers_stay_in_their_own_source_band
      V O Oo KT VS (p i) (R i) π πc (E i) (EP i I)
      (closure (U i)∩AP) P (Pc.inter_left isClosed_closure) Po (inter_subset_right.trans PP)
      (inter_subset_left.trans (UR i I))
    exact ⟨min r (min f q),lt_min r0 (lt_min f0 q0),
      (fun z Z u U P F v V'=>rr z Z u U P F v (V'.trans (min_le_left _ _))),
      (fun x X v V'=>ff x X v ((V'.trans (min_le_right _ _)).trans (min_le_left _ _))),
      (fun x X v V'=>qq x X v ((V'.trans (min_le_right _ _)).trans (min_le_right _ _)))⟩
  let σ (i : ι) := if I : i∈J then Classical.choose (radius i I) else 1
  have σB (i : ι) (I : i∈J) : 0<σ i∧ok i (σ i)∧mark i AF F (σ i)∧mark i AP P (σ i) := by
    simpa only [σ,dite_eq_left I] using Classical.choose_spec (radius i I)
  obtain ⟨ψ,f,a,ψs,ψ0,ψz,aR,den,sm,read⟩ := H.actualS1_finite_true_source_radial_means_glue_one_smooth_read
    V O Oo KT VS π πc J E EP p R U Uc UR σ (fun i I=>(σB i I).1) Q EQ h hs D D0 bound
  let k (i : ι) (z : SpaceTimeModel) := (R i).average ψ (a i) z/(R i).mass ψ z
  let m := (C+B)/2
  let τ := fun x=>f x-m
  have ur (i : ι) (I : i∈J) {x : X} (X : x∈U i) := UR i I (subset_closure X)
  have kr (i : ι) (I : i∈J) (x : X) (X : x∈U i) : f x=k i (e i (π x)) := (read i I x X).2
  have U' (i : ι) (I : i∈J) {x : X} (X : x∈U i) : e i (π x)∈(R i).U := (ur i I X).2.2
  have d (i : ι) (I : i∈J) (z : SpaceTimeModel) (Z : z∈(R i).U) : DifferentiableAt ℝ (k i) z :=
    (((R i).normalized_average_of_same_physical_lsc_value_is_smooth ψ (den i I).1
      (fun z Z=>((den i I).2 z Z).1) (fun z Z=>((den i I).2 z Z).2.2.2.2)
      (a i) (aR i I).1 D D0 (aR i I).2.1).contDiffAt ((R i).Uo.mem_nhds Z)).differentiableAt (by simp)
  refine ⟨τ,?_,?_,?_,?_⟩
  · intro i I
    exact (sm i I).sub contMDiffOn_const
  · intro i I x X u ei z gi g1 unit cau future
    have EK : z∈(R i).K := (R i).UK (U' i I X)
    have pO : z∈L i := ⟨π x,⟨x,subset_closure X,rfl⟩,rfl⟩
    have pace := H.actualS1_same_normalized_native_radial_read_has_half_margin_at_every_supported_launch
      V ε O Oo KT VS (p i) (R i) π Q (E i) (EQ i I) (EP i I) (EO i I)
      h growth (a i) (aR i I).1 D D0 (aR i I).2.1 (aR i I).2.2
      ψ ψ0 z u (U' i I X) (σ i) (k i) (d i I z (U' i I X)) (fun _ _=>rfl)
      ((den i I).2 z EK).2.2.2.1 ((den i I).2 z EK).2.2.2.2
      ((den i I).2 z EK).2.1
      ((σB i I).2.1 z pO u unit cau future)
    let G : Set M := (E i) '' U i
    have Go : IsOpen G := (E i).isOpen_image_of_subset_source (Uo i I)
      (fun x X=>(ur i I X).1)
    have Gπ : π x∈G := ⟨x,X,(EP i I (ur i I X).1).symm⟩
    have zT : z∈ei.target := ei.map_source (ur i I X).2.1
    have N : ∀ᶠ t in 𝓝 z, t∈ei.target∧ei.symm t∈G := by
      have C := ((continuousOn_extChartAt_symm (p i)).continuousAt ((isOpen_extChartAt_target (p i)).mem_nhds zT)).tendsto
      change Tendsto ei.symm (𝓝 z) (𝓝 (ei.symm z)) at C
      have e := ei.left_inv (ur i I X).2.1
      change ei.symm z=π x at e
      rw [e] at C
      have A' : ∀ᶠ t in 𝓝 z,t∈ei.target := (isOpen_extChartAt_target (p i)).eventually_mem zT
      exact A'.and (C.eventually (Go.eventually_mem Gπ))
    have Eq : (τ∘(E i).symm∘ei.symm)=ᶠ[𝓝 z](fun t=>k i t-m) := by
      filter_upwards [N] with t T
      obtain ⟨y,Y,Ey⟩ := T.2
      have P : π y=ei.symm t := (EP i I (ur i I Y).1).trans Ey
      change f ((E i).symm (ei.symm t))-m=k i t-m
      rw [←Ey,(E i).left_inv (ur i I Y).1,kr i I y Y,P,ei.right_inv T.1]
    rw [Eq.fderiv_eq]
    have K' : fderiv ℝ (fun t=>k i t-m) z=fderiv ℝ (k i) z :=
      (((d i I z (U' i I X)).hasFDerivAt.sub_const m)).fderiv
    rw [K']
    exact pace
  · intro i I x X
    let z := e i (π x)
    have Z := (R i).UK (U' i I X.1)
    have E' := H.actualS1_same_average_retains_the_uniform_gap_on_its_true_source_buffer
      V O (p i) (R i) (E i) Q F (EQ i I) h (a i) (aR i I).1 D D0 (aR i I).2.1 (aR i I).2.2
      C D (fun x X=>⟨fpos x X,(bound x).2⟩) z ψ ψ0
      ((den i I).2 z Z).2.2.2.1 ((den i I).2 z Z).2.2.2.2
      (fun v V'=> (σB i I).2.2.1 x ⟨subset_closure X.1,X.2⟩ v
        (le_of_not_gt fun N=>V'.ne' (((den i I).2 z Z).2.1 v N)))
    have J : C≤f x := by rw [kr i I x X.1]; exact E'.1
    change 0<f x-m
    dsimp [m]
    linarith only [BC,J]
  · intro i I x X
    let z := e i (π x)
    have Z := (R i).UK (U' i I X.1)
    have E' := H.actualS1_same_average_retains_the_uniform_gap_on_its_true_source_buffer
      V O (p i) (R i) (E i) Q P (EQ i I) h (a i) (aR i I).1 D D0 (aR i I).2.1 (aR i I).2.2
      0 B (fun x X=>⟨(bound x).1,pneg x X⟩) z ψ ψ0
      ((den i I).2 z Z).2.2.2.1 ((den i I).2 z Z).2.2.2.2
      (fun v V'=> (σB i I).2.2.2 x ⟨subset_closure X.1,X.2⟩ v
        (le_of_not_gt fun N=>V'.ne' (((den i I).2 z Z).2.1 v N)))
    have J : f x≤B := by rw [kr i I x X.1]; exact E'.2
    change f x-m<0
    dsimp [m]
    linarith only [BC,J]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_real_separated_smoothing_keeps_half_causal_margin_and_both_old_signs
