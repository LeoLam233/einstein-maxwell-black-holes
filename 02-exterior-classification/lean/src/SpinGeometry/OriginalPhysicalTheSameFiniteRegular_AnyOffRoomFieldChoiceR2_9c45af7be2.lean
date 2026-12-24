import C30RSeatSpin.OriginalPhysicalTheSameFiniteSignedDoubleNeedsOnlyItsOneActualOriginalSpinAndTheNativeCopiedChartMark
import C30RSeatSpin.OriginalPhysicalTheSameFiniteDoubleDerivesItsWholeOrientationFromTheOriginalPhysicalHandR2
import C30RSeatSpin.OriginalPhysicalTheLiteralPositiveDoubleChartsTransferTheirOwnMarkedGaussHandAndSameCoframesR3
import C30RSeatSpin.OriginalPhysicalTheSameOddFiniteCrossingSuppliesItsOwnHandInputsOnBothPagesAndAtItsSeamR3

/-! Only the regular spatial charts of the actual signed double
are used to select its original-compatible orientation. The full Spin
therefore needs no extension of the odd height or of any physical
spacetime field away from its own actual open room. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

private def theSameActualOrientationForTheSpinConstruction
    {X : Type*} [TopologicalSpace X] (A : ActualSpatialMetricAtlas X)
    (m : X→ℝ)
    (move : ∀p q x,x∈(A.chart p).source→x∈(A.chart q).source→
      m q=m p*actualFiniteCrossingJacobianSign A p q x) : RestActualSpatialClosedOrientedTwo A where
  form := fun _ _=>0
  smoothForm := by intro p i j; exact contDiffOn_const
  skew := by intros; simp
  sign := fun p _=>m p
  signLocal := by intros; exact Filter.EventuallyEq.rfl
  signChange := by
    intro p q x hx
    let d := (actualSpatialJacobian (A.transition p q) (A.chart p x)).det
    change m p*d=m q*|d|
    have E := (actual_finite_crossing_jacobian_sign_reads_the_same_absolute_determinant
      A p q x hx.1 hx.2).2
    change actualFiniteCrossingJacobianSign A p q x*|d|=d at E
    rw [move p q x hx.1 hx.2,mul_assoc,E]
  physicalPull := by intros; simp
  closed := by intros; simp [normCutSpatialPartial,restActualSpatialCyclicDensity]

structure ActualFiniteRegularChartHandData {X : Type*} [TopologicalSpace X]
    (A : ActualSpatialMetricAtlas X) (U : Set X) (ρ : X≃ₜ X) (p : X) where
  targetConvex : Convex ℝ (A.chart p).target
  positivePage : ∀x∈(A.chart p).source,x∈U ↔ 0<A.chart p x 0
  keepsRoom : ∀x∈(A.chart p).source,ρ x∈(A.chart p).source
  reflectsNormal : ∀x∈(A.chart p).source,A.chart p (ρ x)=actualGraphFaceReflect (A.chart p x)

theorem the_true_regular_finite_spatial_chart_pays_its_native_crossing_hand_from_the_coordinate_reflection_alone
    {X : Type*} [TopologicalSpace X] {A : ActualSpatialMetricAtlas X} {U : Set X}
    {ρ : X≃ₜ X} {p : X} (B : ActualFiniteRegularChartHandData A U ρ p)
    (hp : p∉U) (rp : ρ p∉U) :
    (((A.chart p).source∩U).Nonempty ∧ IsPreconnected ((A.chart p).source∩U) ∧ p∈closure U) ∧
    ∀x∈(A.chart p).source,ρ x∈(A.chart p).source ∧
      ContDiffAt ℝ ∞ (A.chart p ∘ ρ ∘ (A.chart p).symm) (A.chart p x) ∧
      (actualSpatialJacobian (A.chart p ∘ ρ ∘ (A.chart p).symm) (A.chart p x)).det= -1 := by
  let K := A.chart p
  have ps : p∈K.source := A.memSource p
  have axis : K p 0=0 := by
    have pp : K p 0≤0 := le_of_not_gt (fun c=>hp ((B.positivePage p ps).mpr c))
    have rr : K (ρ p) 0≤0 :=
      le_of_not_gt (fun c=>rp ((B.positivePage (ρ p) (B.keepsRoom p ps)).mpr c))
    change A.chart p (ρ p) 0≤0 at rr
    rw [B.reflectsNormal p ps,actualGraphFaceReflect_slot] at rr
    simp [actualGraphFaceSign] at rr
    exact le_antisymm pp rr
  let ℓ : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) 0
  have one : ℓ (endUnitAxis 0)=1 := by
    change endUnitAxis (0:Ix3) 0=1
    simp [endUnitAxis]
  obtain ⟨co,cl⟩ := the_actual_regular_finite_chart_has_a_connected_positive_part_and_its_zero_normal_points_are_in_the_original_closure
    K U ℓ (endUnitAxis 0) one B.targetConvex B.positivePage
  obtain ⟨dense,ne⟩ := cl p ps axis
  refine ⟨⟨ne,co,dense⟩,?_⟩
  intro x hx
  let y := K x
  let F := K ∘ ρ ∘ K.symm
  let R := actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap
  have eq : F=ᶠ[𝓝 y] actualGraphFaceReflect := by
    filter_upwards [K.open_target.mem_nhds (K.map_source hx)] with z hz
    have r := B.reflectsNormal (K.symm z) (K.map_target hz)
    change K (ρ (K.symm z))=actualGraphFaceReflect z
    rwa [K.right_inv hz] at r
  have sm : ContDiffAt ℝ ∞ actualGraphFaceReflect y := R.contDiff.contDiffAt
  have mat : actualSpatialTransferMatrix R=Matrix.diagonal actualGraphFaceSign := by
    ext i j
    rw [actual_spatial_transfer_axis,show R (endUnitAxis j)=actualGraphFaceSign j • endUnitAxis j
      from actualGraphFaceReflect_axis j]
    by_cases ij : i=j
    · subst i
      simp [Matrix.diagonal_apply,endUnitAxis]
    · simp [Matrix.diagonal_apply,endUnitAxis,ij,Ne.symm ij]
  refine ⟨B.keepsRoom x hx,sm.congr_of_eventuallyEq eq,?_⟩
  change (actualSpatialTransferMatrix (fderiv ℝ F y)).det= -1
  have dr : fderiv ℝ actualGraphFaceReflect y=R := R.hasFDerivAt.fderiv
  rw [eq.fderiv_eq,dr,mat,Matrix.det_diagonal]
  norm_num [Ix3,actualGraphFaceSign,Fin.prod_univ_succ]

#print axioms the_true_regular_finite_spatial_chart_pays_its_native_crossing_hand_from_the_coordinate_reflection_alone

universe u v w z t
variable {S : Type u} {Ω : Type v} {I : Type w} {Q : Type t}
  [TopologicalSpace S] [T2Space S] [TopologicalSpace Ω] [CompactSpace Ω]
  [Fintype I] [TopologicalSpace Q]

theorem the_same_original_marked_spin_and_its_true_regular_finite_chart_reflections_construct_the_whole_double_without_any_off_room_spacetime_fields
    (Y : I→Type z) [∀i,TopologicalSpace (Y i)]
    (U : I→Set S) (uo : ∀i,IsOpen (U i)) (L a : I→ℝ) (ap : ∀i,0<a i)
    (small : ∀i,2*a i<L i) (sep : Pairwise fun i j=>Disjoint (U i) (U j))
    (orig : ∀i,U i≃ₜΩ×Ico (0:ℝ) (L i))
    (room : ∀i,U i≃ₜY i×Ico (0:ℝ) (L i))
    (radius : ∀i x,(orig i x).2.val=(room i x).2.val)
    (angle : ∀i,Y i)
    (filled : ∀ i (z : NativeChain (Y i) 1),nativeDel1 (Y i) z=0→
      ∃ c : NativeChain (Y i) 2,nativeDel2 (Y i) c=z) :
    let b := actualSpinOriginalFiniteCompactBoundaryHeight U L a orig
    let X := ActualSpinCompactHeightDouble b
    let s := actualSpinSignedCompactHeightDouble b
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let Pos : Set X := {x|0<s x}
    let po : IsOpen Pos := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    let V := ρ ⁻¹' Pos
    let vo := po.preimage ρ.continuous
    let J := actualSpinTheTrueCopiedHalfHomeomorph Pos ρ
    ∀ (pn : Nonempty Pos),
    letI : Nonempty Pos := pn
    letI : Nonempty V := ⟨J.symm (Classical.choice pn)⟩
    ∀ (A : ActualSpatialMetricAtlas X) (e : Pos≃ₜ Q) (C : ActualSpatialMetricAtlas Q)
      (oC : RestActualSpatialClosedOrientedTwo C) (F : ActualC30RMarkedSpinLift C),
      (∀p : Pos,A.chart p.val=actualSpinOriginalChartInThePositiveHalf Pos po e C p) →
      (∀p : Pos,A.metric p.val=C.metric (e p)) →
      (∀p : Pos,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
        (actualSpinOriginalChartInThePositiveHalf Pos po e C p)) →
      (∀p : Pos,A.metric (ρ p.val)=C.metric (e p)) →
      (∀q,SimplyConnectedSpace (C.chart q).source) →
      (∀q y,y∈(C.chart q).target → oC.sign q y*oC.sign q y=1) →
      (∀q y,F.coframe q y=actualPhysicalOrientedSpinCoframe (oC.sign q y) (C.metric q y)) →
      (∀p,p∉Pos → ρ p∉Pos → Nonempty (ActualFiniteRegularChartHandData A Pos ρ p)) →
      (∀p,SimplyConnectedSpace (A.chart p).source) →
      (∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i) →
      (∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) →
      (∀p q,ContDiffOn ℝ ∞ (A.transition p q)
        ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) →
      ∃ (T : ActualC30RMarkedSpinLift A) (h : X→ℝ),
        (∀p,h p=1 ∨ h p= -1) ∧
        (∀p : Pos,h p.val=oC.sign (e p) (C.chart (e p) (e p)) ∧ h (ρ p.val)= -h p.val) ∧
        ∀p y,T.coframe p y=actualPhysicalOrientedSpinCoframe (h p) (A.metric p y) := by
  classical
  intro b X s ρ Pos po V vo J pn
  letI : Nonempty Pos := pn
  letI : Nonempty V := ⟨J.symm (Classical.choice pn)⟩
  intro A e C oC F hc hm hnc hnm cc uc phys crossing conn sym pos sm
  have inv (x : X) : ρ (ρ x)=x := Subtype.ext (Prod.ext rfl (neg_neg _))
  have sepP (x : X) (hp : x∈Pos) : ρ x∉Pos := by
    intro hn
    change 0<s x at hp
    change 0< -s x at hn
    linarith
  let m (p : Pos) := oC.sign (e p) (C.chart (e p) (e p))
  obtain ⟨src,unit,old,preserved⟩ :=
    the_literal_positive_double_charts_have_the_original_mark_and_the_original_coframe_on_the_same_physical_target
      A Pos po e C oC F hc hm cc uc phys
  have geometry (p : X) (hp : p∉Pos) (rp : ρ p∉Pos) :=
    the_true_regular_finite_spatial_chart_pays_its_native_crossing_hand_from_the_coordinate_reflection_alone
      (Classical.choice (crossing p hp rp)) hp rp
  have ca (p q x : X) (xp : x∈(A.chart p).source) (xq : x∈(A.chart q).source) :
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x) := by
    let W := (A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source
    have wo : IsOpen W :=
      (A.chart p).symm.continuousOn.isOpen_inter_preimage (A.chart p).open_target (A.chart q).open_source
    have yW : A.chart p x∈W := by
      refine ⟨(A.chart p).map_source xp,?_⟩
      change (A.chart p).symm (A.chart p x)∈(A.chart q).source
      rwa [(A.chart p).left_inv xp]
    exact ((sm p q) _ yW).contDiffAt (wo.mem_nhds yW)
  have copy (p : Pos) : A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (A.chart p.val) := by
    rw [hc p]
    exact hnc p
  obtain ⟨h,hu,hand,move⟩ :=
    the_same_physical_finite_double_has_its_actual_chart_hands_from_the_one_original_orientation
      A Pos ρ inv sepP src copy m unit old ca (fun p hp rp=>(geometry p hp rp).1)
      (fun p hp rp=>(geometry p hp rp).2)
  let o := theSameActualOrientationForTheSpinConstruction A h move
  have plus (p : Pos) (y : SpaceModel) (hy : y∈((A.restrictOpen Pos po).chart p).target) :
      F.coframe (e p) y=actualPhysicalOrientedSpinCoframe (o.sign p.val y) (A.metric p.val y) := by
    change F.coframe (e p) y=actualPhysicalOrientedSpinCoframe (h p.val) (A.metric p.val y)
    rw [(hand p).1]
    exact preserved p y hy
  have minus (p : V) (y : SpaceModel) (hy : y∈((A.restrictOpen V vo).chart p).target) :
      F.coframe (e (J p)) y=actualPhysicalOrientedSpinCoframe (-o.sign p.val y) (A.metric p.val y) := by
    let q := J p
    have rq : ρ q.val=p.val := inv p.val
    have cp : A.chart p.val=ρ.toOpenPartialHomeomorph.trans (A.chart q.val) := rq ▸ copy q
    have t : y∈(A.chart p.val).target := by
      change y∈(A.restrictOpenChart V vo p).target at hy
      rw [A.restrictOpenChart_target V vo p] at hy
      exact hy.1
    have tq : y∈(A.chart q.val).target := by
      rw [cp,OpenPartialHomeomorph.trans_target] at t
      exact t.1
    have g : A.metric p.val=A.metric q.val := (rq ▸ hnm q).trans (hm q).symm
    have hq : h p.val= -h q.val := by
      rw [←rq,(hand q).2,(hand q).1]
    have yq : y∈((A.restrictOpen Pos po).chart q).target := by
      rw [(actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart
        (Uo:=po) e C hc).2.2.1 q]
      rwa [hc q,actual_spin_the_original_positive_chart_keeps_its_whole_written_target] at tq
    change F.coframe (e q) y=actualPhysicalOrientedSpinCoframe (-h p.val) (A.metric p.val y)
    rw [hq,neg_neg,g]
    exact plus q y yq
  have sq (p : X) (y : SpaceModel) (_ : y∈(A.chart p).target) : o.sign p y*o.sign p y=1 := by
    change h p*h p=1
    rcases hu p with E | E <;> rw [E] <;> norm_num
  obtain ⟨T,ht⟩ := the_one_actual_original_spin_and_its_own_reflected_chart_marks_give_the_whole_same_finite_signed_double_spin_without_an_independent_copy
    Y U uo L a ap small sep orig room radius angle filled pn A o e C F hc hm hnc hnm plus minus conn sq sym pos sm
  refine ⟨T,h,hu,fun p=>⟨(hand p).1,?_⟩,ht⟩
  rw [(hand p).2,(hand p).1]

#print axioms the_same_original_marked_spin_and_its_true_regular_finite_chart_reflections_construct_the_whole_double_without_any_off_room_spacetime_fields
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin