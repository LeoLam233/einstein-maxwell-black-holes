import C30RSeatSpin.OriginalPhysicalTheSamePhysicalDoubleObtainsOneSmoothSpinFromItsOwnSignedFiniteCollarsWithoutRoundChartsR5
import C30RSeatSpin.OriginalPhysicalTheSameOriginalSpinLiftSuppliesBothCanonicalSignedRestrictionsWithOneTrueCopyHalfTurn

/-! The actual finite double consumes one marked Spin lift from its
original open half. Its literal reflected chart registration and its
actual signed orientation pay the second restriction internally. Both
restrictions are put into the already checked singular gluing theorem
on this very signed-height carrier. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford SpinEnd RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

universe u v w z t
variable {S : Type u} {Ω : Type v} {I : Type w} {Q : Type t}
  [TopologicalSpace S] [T2Space S] [TopologicalSpace Ω] [CompactSpace Ω]
  [Fintype I] [TopologicalSpace Q]

private theorem actual_spin_restriction_marks_transport_to_the_literal_equal_open_half
    {X : Type u} [TopologicalSpace X] {A : ActualSpatialMetricAtlas X}
    (o : RestActualSpatialClosedOrientedTwo A)
    (V V' : Set X) (vo : IsOpen V) (vo' : IsOpen V') [Nonempty V] [Nonempty V']
    (eq : V=V')
    (F : ActualC30RMarkedSpinLift (A.restrictOpen V vo))
    (marked : ∀p : V,∀y∈((A.restrictOpen V vo).chart p).target,
      F.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p.val y) (A.metric p.val y)) :
    ∃ F' : ActualC30RMarkedSpinLift (A.restrictOpen V' vo'),
      ∀p : V',∀y∈((A.restrictOpen V' vo').chart p).target,
        F'.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p.val y) (A.metric p.val y) := by
  subst V'
  exact ⟨F,marked⟩

theorem the_one_actual_original_spin_and_its_own_reflected_chart_marks_give_the_whole_same_finite_signed_double_spin_without_an_independent_copy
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
    ∀ (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A)
      (e : Pos≃ₜ Q) (C : ActualSpatialMetricAtlas Q) (F : ActualC30RMarkedSpinLift C),
      (∀p : Pos,A.chart p.val=actualSpinOriginalChartInThePositiveHalf Pos po e C p) →
      (∀p : Pos,A.metric p.val=C.metric (e p)) →
      (∀p : Pos,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
        (actualSpinOriginalChartInThePositiveHalf Pos po e C p)) →
      (∀p : Pos,A.metric (ρ p.val)=C.metric (e p)) →
      (∀p : Pos,∀y∈((A.restrictOpen Pos po).chart p).target,
        F.coframe (e p) y=actualPhysicalOrientedSpinCoframe (o.sign p.val y) (A.metric p.val y)) →
      (∀p : V,∀y∈((A.restrictOpen V vo).chart p).target,
        F.coframe (e (J p)) y=actualPhysicalOrientedSpinCoframe (-o.sign p.val y) (A.metric p.val y)) →
      (∀p,SimplyConnectedSpace (A.chart p).source) →
      (∀p y,y∈(A.chart p).target→ o.sign p y*o.sign p y=1) →
      (∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i) →
      (∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) →
      (∀p q,ContDiffOn ℝ ∞ (A.transition p q)
        ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) →
      ∃ T : ActualC30RMarkedSpinLift A,∀p y,
        T.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y) := by
  intro b X s ρ Pos po V vo J pn
  letI : Nonempty Pos := pn
  letI : Nonempty V := ⟨J.symm (Classical.choice pn)⟩
  intro A o e C F hc hm hnc hnm pp mn conn unit sym pos sm
  have inv (x : X) : ρ (ρ x)=x := by
    exact Subtype.ext (Prod.ext rfl (neg_neg _))
  obtain ⟨GP,GN,MP,MN,_,_⟩ :=
    one_original_marked_spin_lift_registers_both_actual_double_restrictions_with_the_same_canonical_coframes_after_the_genuine_copy_half_turn
      po A o e C F ρ inv hc hm hnc hnm pp mn
  let Neg : Set X := {x|s x<0}
  have no : IsOpen Neg := isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  have eq : V=Neg := by
    ext x
    change 0< -s x↔s x<0
    exact neg_pos
  have nn : Nonempty Neg := eq ▸ (inferInstance : Nonempty V)
  letI : Nonempty Neg := nn
  obtain ⟨HN,hmN⟩ :=
    actual_spin_restriction_marks_transport_to_the_literal_equal_open_half o V Neg vo no eq GN MN
  exact the_original_signed_finite_height_double_has_one_smooth_marked_spin_using_only_its_two_true_restrictions_and_the_same_physical_face_cycles
    Y U uo L a ap small sep orig room radius angle filled pn nn A o po no GP HN MP hmN conn unit sym pos sm

#print axioms the_one_actual_original_spin_and_its_own_reflected_chart_marks_give_the_whole_same_finite_signed_double_spin_without_an_independent_copy
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

