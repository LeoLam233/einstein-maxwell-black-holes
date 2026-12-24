import integration_tod3.SpinActualTheOriginalSphericalBoundaryProductsAutomaticallySupplyAllPhysicalSpinCrossingInputsOnTheSameSelectedDouble
import integration_tod3.SpinActualOneOriginalOrbitSpinLiftSufficesForTheWholeRealDoubleWithNoCopiedSpinDataR8
import integration_tod3.SpinActualTheProperCopyHalfTurnPreservesTheOriginalSpinBundleAndPaysItsNativeCanonicalCoframesOnBothHalvesAndTheSeam
import integration_tod3.SpinActualReexpressingTheSameOriginalMetricInTheChosenSeamAtlasPreservesItsGenuinePhysicalIsometry
import integration_tod3.SpinActualTheConstructedPhysicalMetricChartsAreThemselvesTheSmoothManifoldUsedByTheDiracTests
import integration_tod3.SpinActualTheTrueWholeSphericalCollarsPayTheVanishingCompactSeamInTheSamePhysicalVolume
import integration_tod3.SpinActualMarkedHilbertFrames

/-! The actual original spherical boundary products determine all
of the geometric data used to glue the physical spin lift. The
positive original metric and its true copy away from the seam are
unchanged; each whole annular room acquires its Gram from that
metric, on the same double. The theorem consumes only the one
original spin lift on the actual open orbit section. A fixed proper
rotation is used only in copied native spin frames so that the exact
one-axis Gauss coframe convention holds also in the copied half. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Filter Topology Matrix MeasureTheory Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000

variable {X N I : Type*} [TopologicalSpace X] [TopologicalSpace N]

private theorem actual_spin_full_native_targets_keep_their_canonical_coframes_under_the_same_fixed_copy_half_turn
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (ρ : M≃ₜ M)
    (inv : ∀x,ρ (ρ x)=x) (sep : ∀x∈U,ρ x∉U) (μ : U→ℝ) (u : ∀p,μ p=1 ∨ μ p= -1)
    (original : ∀(p:U) y,y∈(A.chart p.val).target→ F.coframe p.val y=
      actualPhysicalOrientedSpinCoframe (μ p) (A.metric p.val y))
    (copy : ∀(p:U) y,y∈(A.chart (ρ p.val)).target→ F.coframe (ρ p.val) y=
      -(actualPhysicalOrientedSpinCoframe (μ p) (A.metric (ρ p.val) y)))
    (seam : ∀x,x∉U→ρ x∉U→∃σ:ℝ,(σ=1 ∨ σ= -1) ∧
      ∀y,F.coframe x y=actualPhysicalOrientedSpinCoframe σ (A.metric x y)) :
    ∃ (S : ActualC30RMarkedSpinLift A) (mark : M→ℝ),
      (∀x,mark x=1 ∨ mark x= -1) ∧
      (∀x y,y∈(A.chart x).target→ S.coframe x y=actualPhysicalOrientedSpinCoframe (mark x) (A.metric x y)) ∧
      (∀p:U,S.coframe p.val=F.coframe p.val ∧ mark p.val=μ p) ∧
      (∀p q:U,∀x,S.lift p.val q.val x=F.lift p.val q.val x) ∧
      ∀p:U,mark (ρ p.val)= -μ p := by
  classical
  let Q : M→ NativeSpinQuaternion := fun x=>if ρ x∈U then actualSpinCopyFirstAxisHalfTurn else actualSpinQOne
  have uq (x : M) : nativeSpinQNorm (Q x)=1 := by
    by_cases h : ρ x∈U
    · simpa only [Q,if_pos h] using actual_spin_the_copy_first_axis_half_turn_is_a_true_unit_quaternion
    · simp [Q,if_neg h,actualSpinQOne,nativeSpinQNorm,dot]
  let S := F.actualChartConstantGauge Q uq
  let m : M→ℝ := fun x=>if hx:x∈U then μ ⟨x,hx⟩ else
    if hn:ρ x∈U then -(μ ⟨ρ x,hn⟩) else Classical.choose (seam x hx hn)
  have keep (x : M) (hx : ρ x∉U) : S.coframe x=F.coframe x :=
    (F.actual_constant_gauge_leaves_the_true_unit_marked_chart_and_both_unit_overlap_endpoints_unchanged
      Q uq x x x (if_neg hx) (if_neg hx)).1
  have originalMark (p : U) : m p.val=μ p := by simp only [m,dite_eq_left p.property]
  have copyMark (p : U) : m (ρ p.val)= -μ p := by
    have back : ρ (ρ p.val)∈U := by rw [inv p.val];exact p.property
    have read : (⟨ρ (ρ p.val),back⟩ : U)=p := Subtype.ext (inv p.val)
    simp only [m,dite_eq_right (sep p.val p.property),dite_eq_left back,read]
  refine ⟨S,m,?_,?_,fun p=>⟨keep p.val (sep p.val p.property),originalMark p⟩,?_,copyMark⟩
  · intro x
    by_cases hx : x∈U
    · simp only [m,dite_eq_left hx]
      exact u ⟨x,hx⟩
    · by_cases hn : ρ x∈U
      · rcases u ⟨ρ x,hn⟩ with h|h
        · exact Or.inr (by simp only [m,dite_eq_right hx,dite_eq_left hn,h])
        · exact Or.inl (by simp only [m,dite_eq_right hx,dite_eq_left hn,h,neg_neg])
      · simp only [m,dite_eq_right hx,dite_eq_right hn]
        exact (Classical.choose_spec (seam x hx hn)).1
  · intro x y hy
    by_cases hx : x∈U
    · rw [keep x (sep x hx),show m x=μ ⟨x,hx⟩ from originalMark ⟨x,hx⟩]
      exact original ⟨x,hx⟩ y hy
    · by_cases hn : ρ x∈U
      · have H := copy (⟨ρ x,hn⟩ : U) y
        change y∈(A.chart (ρ (ρ x))).target→ F.coframe (ρ (ρ x)) y=
          -(actualPhysicalOrientedSpinCoframe (μ ⟨ρ x,hn⟩) (A.metric (ρ (ρ x)) y)) at H
        rw [inv x] at H
        rw [show m x= -(μ ⟨ρ x,hn⟩) from by simp only [m,dite_eq_right hx,dite_eq_left hn]]
        change nativeSpinQMatrix (Q x)*F.coframe x y=_
        rw [show Q x=actualSpinCopyFirstAxisHalfTurn from if_pos hn,H hy]
        exact actual_spin_the_copy_first_axis_half_turn_corrects_the_full_coframe_negation_to_the_native_single_axis_sign _ _
      · rw [keep x hn]
        simp only [m,dite_eq_right hx,dite_eq_right hn]
        exact (Classical.choose_spec (seam x hx hn)).2 y
  · intro p q x
    exact (F.actual_constant_gauge_leaves_the_true_unit_marked_chart_and_both_unit_overlap_endpoints_unchanged
      Q uq p.val q.val x (if_neg (sep p.val p.property)) (if_neg (sep q.val q.property))).2

theorem actual_spin_the_one_original_two_sheet_metric_supplies_the_exact_full_target_spin_mark_and_its_same_physical_isometry_in_all_unchanged_and_new_seam_rooms
    {b : X→ℝ} [Fintype I] (rooms : ActualSpinDisjointOriginalSphericalBoundaryProducts b I) (bn : ∀ x,0≤b x)
    [MeasurableSpace (ActualSpinCompactHeightDouble b)] [BorelSpace (ActualSpinCompactHeightDouble b)]
    [Nonempty (ActualSpinCompactHeightDouble b)] [SecondCountableTopology (ActualSpinCompactHeightDouble b)]
    [Nonempty (actualSpinGenuineOriginalOpenHalfOfConstructedDouble b)]
    (A : ActualSpatialMetricAtlas (ActualSpinCompactHeightDouble b))
    (old : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target → (A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target → ∀ v : Tangent,v≠0 → 0<spinPhysicalQuadratic (A.metric p y) v)
    (toOld : ∀ i p x,x∈(rooms.actualRegisteredCrossingChart bn i).source → x∈(A.chart p).source →
      ContDiffAt ℝ ∞ (A.chart p ∘ (rooms.actualRegisteredCrossingChart bn i).symm) (rooms.actualRegisteredCrossingChart bn i x))
    (fromOld : ∀ i p x,x∈(rooms.actualRegisteredCrossingChart bn i).source → x∈(A.chart p).source →
      ContDiffAt ℝ ∞ (rooms.actualRegisteredCrossingChart bn i ∘ (A.chart p).symm) (A.chart p x)) :
    let U := actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
    let Uo := actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open b
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    (e : U ≃ₜ N) → (P : ActualSpatialMetricAtlas N) → (F : ActualC30RMarkedSpinLift P) →
    (∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p) →
    (∀ p : U,A.metric p.val=P.metric (e p)) →
    (∀ p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (actualSpinOriginalChartInThePositiveHalf U Uo e P p)) →
    (∀ p : U,A.metric (ρ p.val)=P.metric (e p)) →
    (σ : N→ℝ) → (∀p,σ p=1 ∨ σ p= -1) →
    (∀p y,y∈(P.chart p).target→ F.coframe p y=actualPhysicalOrientedSpinCoframe (σ p) (P.metric p y)) →
    ∃ (C : ActualSpatialMetricAtlas (ActualSpinCompactHeightDouble b)) (W : ActualC30RMarkedSpinLift C)
      (mark : ActualSpinCompactHeightDouble b→ℝ),
      C.volume=A.volume ∧
      (ActualNativeSpatialIsometry A ρ → ActualNativeSpatialIsometry C ρ) ∧
      (∀x,actualSpinSignedCompactHeightDouble b x=0→∃i,
        x∈(rooms.actualRegisteredCrossingChart bn i).source ∧ C.chart x=rooms.actualRegisteredCrossingChart bn i ∧
          C.metric x=actualSpinOriginalGramInNewCrossingCoordinates A (rooms.actualRegisteredCrossingChart bn i)) ∧
      (∀ p : U,C.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p ∧ C.metric p.val=P.metric (e p)) ∧
      (∀ p : U,C.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (actualSpinOriginalChartInThePositiveHalf U Uo e P p) ∧ C.metric (ρ p.val)=P.metric (e p)) ∧
      (∀ p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q)) ∧
      (∀ p y,y∈(C.chart p).target → (C.metric p y).transpose=C.metric p y ∧
        ∀ v : Tangent,v≠0 → 0<spinPhysicalQuadratic (C.metric p y) v) ∧
      (∀ p : U,W.coframe p.val=F.coframe (e p) ∧ mark p.val=σ (e p)) ∧
      (∀ p q x : U,W.lift p.val q.val x.val=F.lift (e p) (e q) (e x)) ∧
      (∀p:U,mark (ρ p.val)= -σ (e p)) ∧
      (∀x,mark x=1 ∨ mark x= -1) ∧
      (∀x y,y∈(C.chart x).target→ W.coframe x y=actualPhysicalOrientedSpinCoframe (mark x) (C.metric x y)) ∧
      C.volume {x : ActualSpinCompactHeightDouble b | actualSpinSignedCompactHeightDouble b x=0}=0 ∧
      Nonempty (ActualSpinBorelPartition C) ∧
      letI : ChartedSpace SpaceModel (ActualSpinCompactHeightDouble b) := C.actualSamePhysicalChartedSpace
      IsManifold CutModel ∞ (ActualSpinCompactHeightDouble b) ∧
        (∀ p,ContMDiffOn CutModel CutModel ∞ (C.chart p).symm (C.chart p).target) ∧
        ∀ a : ActualSpinCompactHeightDouble b→ℝ,
          ContMDiff CutModel 𝓘(ℝ) ∞ a→ restActualSpatialWrittenSmooth C a := by
  classical
  intro U Uo ρ e P F ca ga cb gb σ σu σread
  let s := actualSpinSignedCompactHeightDouble b
  let o := rooms.actualSignedSeamAnchor bn
  have vi (x : ActualSpinCompactHeightDouble b) : ρ (ρ x)=x :=
    (actual_spin_the_real_reflection_swaps_open_sides_and_identifies_exactly_the_original_marked_zero_height b bn x).1
  have flip (x : ActualSpinCompactHeightDouble b) : s (ρ x)= -s x := rfl
  have sep (x : ActualSpinCompactHeightDouble b) (hx : x∈U) : ρ x∉U := by
    intro q
    have h : 0<s x := hx
    have k : 0<s (ρ x) := q
    rw [flip] at k
    linarith only [h,k]
  obtain ⟨C,vol,away,eqChart,eqSeam,coverSeam,disj,smooth,fp⟩ :=
    rooms.actual_the_same_original_metric_and_true_spherical_products_select_the_exact_crossing_Gram_charts_while_preserving_both_original_metric_halves
      bn A old sym pos toOld fromOld
  have g (p : U) : s p.val≠0 := (show 0<s p.val from p.property).ne'
  have h (p : U) : s (ρ p.val)≠0 := by rw [flip]; exact neg_ne_zero.mpr (g p)
  have z (x : ActualSpinCompactHeightDouble b) (hx : x∉U) (hρ : ρ x∉U) : s x=0 := by
    have xle : s x≤0 := not_lt.mp hx
    have tle : s (ρ x)≤0 := not_lt.mp hρ
    rw [flip] at tle
    linarith only [xle,tle]
  have cover (x : ActualSpinCompactHeightDouble b) (hx : x∉U) (hρ : ρ x∉U) : ∃ i,x∈(C.chart (o i)).source :=
    coverSeam x (z x hx hρ)
  have keep (i : I) (x : ActualSpinCompactHeightDouble b) (hx : x∈(C.chart (o i)).source) : ρ x∈(C.chart (o i)).source := by
    rw [(eqChart i).1] at hx ⊢
    exact (rooms.actualRegisteredCrossingChart_has_all_the_same_original_collar_rows bn i).2.2.1 x hx
  have nz (i : I) (x : ActualSpinCompactHeightDouble b) (hx : x∈(C.chart (o i)).source) : C.chart (o i) x≠0 := by
    rw [(eqChart i).1] at hx ⊢
    exact (rooms.actualRegisteredCrossingChart_has_all_the_same_original_collar_rows bn i).2.2.2.1 x hx
  have inversion (i : I) (x : ActualSpinCompactHeightDouble b) (hx : x∈(C.chart (o i)).source) :
      C.chart (o i) (ρ x)=((‖C.chart (o i) x‖^2)⁻¹:ℝ) • C.chart (o i) x := by
    rw [(eqChart i).1] at hx ⊢
    exact (rooms.actualRegisteredCrossingChart_has_all_the_same_original_collar_rows bn i).2.2.2.2.1 x hx
  let band := fun i => (actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo C (o i)).source
  have bandRead (i : I) : band i = (Subtype.val : U→ ActualSpinCompactHeightDouble b) ⁻¹' (rooms.actualRegisteredCrossingChart bn i).source := by
    change (actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo C (o i)).source = _
    rw [C.actualSpinInwardCrossing_source Uo (o i),(eqChart i).1]
  have witness (i : I) : Nonempty (band i) := by
    rw [bandRead i]
    exact (rooms.actualRegisteredCrossingChart_has_all_the_same_original_collar_rows bn i).2.2.2.2.2.1
  have wholeBand (i : I) : (band i) ≃ₜ (Ioo (0:ℝ) (rooms.height i) × ActualEndUnitSphere) := by
    rw [bandRead i]
    let original : ((Subtype.val : U→ ActualSpinCompactHeightDouble b) ⁻¹' (rooms.actualRegisteredCrossingChart bn i).source : Set U) ≃ₜ
        (ActualEndUnitSphere × Ioo (0:ℝ) (rooms.height i)) :=
      Classical.choice (rooms.actualRegisteredCrossingChart_has_all_the_same_original_collar_rows bn i).2.2.2.2.2.2
    let swap : (ActualEndUnitSphere × Ioo (0:ℝ) (rooms.height i)) ≃ₜ
        (Ioo (0:ℝ) (rooms.height i) × ActualEndUnitSphere) := {
      toFun:=Prod.swap,invFun:=Prod.swap,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,
      continuous_toFun:=continuous_snd.prodMk continuous_fst,
      continuous_invFun:=continuous_snd.prodMk continuous_fst }
    exact original.trans swap
  have sm (i : I) (y : SpaceModel) (hy : y∈(C.chart (o i)).target) (a d : Ix3) : C.metric (o i) y a d=C.metric (o i) y d a :=
    congrFun (congrFun (fp i y hy).1 d) a
  have plus (p : U) : C.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p ∧ C.metric p.val=P.metric (e p) :=
    ⟨(away p.val (g p)).1.trans (ca p),(away p.val (g p)).2.trans (ga p)⟩
  have minus (p : U) : C.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (actualSpinOriginalChartInThePositiveHalf U Uo e P p) ∧ C.metric (ρ p.val)=P.metric (e p) :=
    ⟨(away (ρ p.val) (h p)).1.trans (cb p),(away (ρ p.val) (h p)).2.trans (gb p)⟩
  obtain ⟨W₀,sg,su,f₁,l₁,f₂,_,sameSeam⟩ := actual_spin_one_literal_original_orbit_lift_and_its_genuine_spherical_crossings_supply_the_entire_doubled_spin_bundle_with_its_own_true_seam_coframes
    (A:=C) U Uo e P F ρ vi sep (fun p=>(plus p).1) (fun p=>(plus p).2) (fun p=>(minus p).1) (fun p=>(minus p).2)
    smooth o cover (fun i x a d h=>eqSeam i x (z x a d) h) disj keep nz inversion sm (fun i y h=>(fp i y h).2)
    (fun i=>Ioo (0:ℝ) (rooms.height i)) (fun _=>convex_Ioo _ _) wholeBand witness
  have tp (p : U) : (C.chart p.val).target=(P.chart (e p)).target := by
    rw [(plus p).1]
    exact actual_spin_the_original_positive_chart_keeps_its_whole_written_target U Uo e P p
  have tm (p : U) : (C.chart (ρ p.val)).target=(P.chart (e p)).target := by
    let d := actualSpinOriginalChartInThePositiveHalf U Uo e P p
    have allTarget : (ρ.toOpenPartialHomeomorph.trans d).target=d.target := by
      rw [OpenPartialHomeomorph.trans_target]
      change d.target∩d.symm ⁻¹' (Set.univ : Set (ActualSpinCompactHeightDouble b))=d.target
      rw [Set.preimage_univ,Set.inter_univ]
    rw [(minus p).1,allTarget]
    exact actual_spin_the_original_positive_chart_keeps_its_whole_written_target U Uo e P p
  let μ : U→ℝ := σ ∘ e
  have pg (p : U) (y : SpaceModel) (hy : y∈(C.chart p.val).target) :
      W₀.coframe p.val y=actualPhysicalOrientedSpinCoframe (μ p) (C.metric p.val y) := by
    rw [f₁ p,(plus p).2]
    rw [tp p] at hy
    exact σread (e p) y hy
  have ng (p : U) (y : SpaceModel) (hy : y∈(C.chart (ρ p.val)).target) :
      W₀.coframe (ρ p.val) y= -(actualPhysicalOrientedSpinCoframe (μ p) (C.metric (ρ p.val) y)) := by
    rw [f₂ p y,(minus p).2]
    rw [tm p] at hy
    exact congrArg (fun B : SpinRealMatrix=> -B) (σread (e p) y hy)
  have seam (x : ActualSpinCompactHeightDouble b) (hx : x∉U) (hρ : ρ x∉U) :
      ∃ u : ℝ,(u=1 ∨ u= -1) ∧ ∀y,W₀.coframe x y=actualPhysicalOrientedSpinCoframe u (C.metric x y) := by
    obtain ⟨i,_,read⟩ := sameSeam x hx hρ
    exact ⟨sg i,su i,read⟩
  obtain ⟨W,mark,mu,mc,up,oldLift,down⟩ :=
    actual_spin_full_native_targets_keep_their_canonical_coframes_under_the_same_fixed_copy_half_turn
      W₀ U ρ vi sep μ (fun p=>σu (e p)) pg ng seam
  have gram (p : ActualSpinCompactHeightDouble b) (y : SpaceModel) (hy : y∈(C.chart p).target) :
      (C.metric p y).transpose=C.metric p y ∧ ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p y) v := by
    by_cases hz : s p=0
    · obtain ⟨i,mem⟩ := coverSeam p hz
      have eq := eqSeam i p hz mem
      rw [eq.1] at hy
      rw [eq.2]
      exact fp i y hy
    · have eq := away p hz
      rw [eq.1] at hy
      rw [eq.2]
      exact ⟨sym p y hy,pos p y hy⟩
  have seamRead (x : ActualSpinCompactHeightDouble b) (hx : s x=0) : ∃i,
      x∈(rooms.actualRegisteredCrossingChart bn i).source ∧ C.chart x=rooms.actualRegisteredCrossingChart bn i ∧
        C.metric x=actualSpinOriginalGramInNewCrossingCoordinates A (rooms.actualRegisteredCrossingChart bn i) := by
    obtain ⟨i,own⟩ := coverSeam x hx
    have eq := eqSeam i x hx own
    exact ⟨i,(eqChart i).1 ▸ own,eq.1.trans (eqChart i).1,eq.2.trans (eqChart i).2⟩
  obtain ⟨R,Rchart,Rgram⟩ := actual_spin_any_genuine_smooth_extra_coordinate_automatically_gets_its_own_old_doubled_Gram_all_jets_and_both_metric_changes
    A (rooms.actualRegisteredCrossingChart bn) old toOld fromOld
  have oldAt (p q x : ActualSpinCompactHeightDouble b) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
      ContDiffAt ℝ ∞ (A.chart q ∘ (A.chart p).symm) (A.chart p x) := by
    have own : A.chart p x∈(A.spinOverlap p q:Set SpaceModel) := by
      refine ⟨(A.chart p).map_source hp,?_⟩
      change (A.chart p).symm (A.chart p x)∈(A.chart q).source
      rwa [(A.chart p).left_inv hp]
    exact ((old p q) _ own).contDiffAt ((A.spinOverlap p q).isOpen.mem_nhds own)
  have mixed (p q x : ActualSpinCompactHeightDouble b) (hp : x∈(C.chart p).source) (hq : x∈(A.chart q).source) :
      ContDiffAt ℝ ∞ (A.chart q ∘ (C.chart p).symm) (C.chart p x) ∧
      ContDiffAt ℝ ∞ (C.chart p ∘ (A.chart q).symm) (A.chart q x) ∧
      C.metric p (C.chart p x)=actualNativeSpatialMetricPull (A.metric q)
        (A.chart q ∘ (C.chart p).symm) (C.chart p x) ∧
      A.metric q (A.chart q x)=actualNativeSpatialMetricPull (C.metric p)
        (C.chart p ∘ (A.chart q).symm) (A.chart q x) := by
    by_cases hz : s p=0
    · obtain ⟨i,_,ch,ge⟩ := seamRead p hz
      have ch' : C.chart p=R.chart i := ch.trans (congrFun Rchart i).symm
      have ge' : C.metric p=R.metric i := ge.trans (Rgram i).symm
      rw [ch'] at hp ⊢
      rw [ge']
      exact ⟨R.toOld i q x hp hq,R.fromOld i q x hp hq,R.metricToOld i q x hp hq,R.metricFromOld i q x hp hq⟩
    · have eq := away p hz
      rw [eq.1] at hp ⊢
      rw [eq.2]
      exact ⟨oldAt p q x hp hq,oldAt q p x hq hp,A.metricTransition p q x ⟨hp,hq⟩,
        A.metricTransition q p x ⟨hq,hp⟩⟩
  have iso (H : ActualNativeSpatialIsometry A ρ) : ActualNativeSpatialIsometry C ρ :=
    actual_spin_two_true_chart_choices_of_one_spatial_metric_preserve_the_same_physical_reflection_with_all_native_isometry_rows
      A C ρ H (fun p q x hp hq=>(mixed p q x hp hq).1) (fun p q x hp hq=>(mixed p q x hp hq).2.1)
      (fun p q x hp hq=>(mixed p q x hp hq).2.2.1) (fun p q x hp hq=>(mixed p q x hp hq).2.2.2)
  have sc : Continuous s := continuous_snd.comp continuous_subtype_val
  have unitSeam (i : I) (x : ActualSpinCompactHeightDouble b)
      (hx : x∈(C.chart (o i)).source) (hz : s x=0) : C.chart (o i) x∈Metric.sphere 0 1 := by
    let y := C.chart (o i) x
    have fy : ρ x=x :=
      (actual_spin_the_real_reflection_swaps_open_sides_and_identifies_exactly_the_original_marked_zero_height b bn x).2.2.2.1.mpr hz
    have calcY : y=((‖y‖^2)⁻¹:ℝ) • y := by
      have E := inversion i x hx
      rw [fy] at E
      exact E
    have py : 0<‖y‖ := norm_pos_iff.mpr (nz i x hx)
    have q := congrArg norm calcY
    have a : 0≤((‖y‖^2)⁻¹:ℝ) := inv_nonneg.mpr (sq_nonneg _)
    rw [norm_smul,Real.norm_of_nonneg a] at q
    have coef : (1:ℝ)=(‖y‖^2)⁻¹ := mul_right_cancel₀ py.ne'
      (by simpa only [one_mul] using q)
    have square : ‖y‖^2=1 := by
      simpa only [inv_one,inv_inv] using (congrArg Inv.inv coef).symm
    have unit : ‖y‖=1 := by
      rw [←Real.sqrt_sq py.le,square,Real.sqrt_one]
    simpa only [Metric.mem_sphere,dist_zero_right] using unit
  have null : C.volume {x : ActualSpinCompactHeightDouble b | s x=0}=0 :=
    actual_spin_finitely_many_true_native_annular_charts_pay_the_same_compact_signed_seam_nullness
      C s sc o (fun x hx=>mem_iUnion.mpr (coverSeam x hx)) unitSeam
  have genuineTransition (p q x : ActualSpinCompactHeightDouble b)
      (hp : x∈(C.chart p).source) (hq : x∈(C.chart q).source) :
      ContDiffAt ℝ ∞ (C.transition p q) (C.chart p x) := by
    have h : C.chart p x∈C.spinOverlap p q := by
      refine ⟨(C.chart p).map_source hp,?_⟩
      change (C.chart p).symm (C.chart p x)∈(C.chart q).source
      rwa [(C.chart p).left_inv hp]
    exact ((smooth p q) _ h).contDiffAt ((C.spinOverlap p q).isOpen.mem_nhds h)
  have realManifold :=
    C.actual_the_same_doubled_manifold_supplies_the_real_chart_inverses_and_cutoff_compatibility_without_a_new_atlas
      genuineTransition
  exact ⟨C,W,mark,vol,iso,seamRead,plus,minus,smooth,gram,fun p=>⟨(up p).1.trans (f₁ p),(up p).2⟩,
    fun p q x=>(oldLift p q x.val).trans (l₁ p q x),down,mu,mc,null,
    C.actual_spin_borel_partition_nonempty,realManifold⟩

#print axioms actual_spin_the_one_original_two_sheet_metric_supplies_the_exact_full_target_spin_mark_and_its_same_physical_isometry_in_all_unchanged_and_new_seam_rooms
end
end EMClassification.Tod3.SpinEnd
