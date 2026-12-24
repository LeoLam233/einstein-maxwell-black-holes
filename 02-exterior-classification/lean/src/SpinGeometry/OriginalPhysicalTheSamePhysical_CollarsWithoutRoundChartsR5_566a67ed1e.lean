import C30RSeatSpin.OriginalPhysicalTheGenuineInwardHomotopiesOfTheActualDoubleCarryItsSameClosedSpinObstructionToTheOriginalOpenHalves
import C30RSeatSpin.OriginalPhysicalTheOriginalHalfSpinLiftAnnulsTheSameAmbientDoubleSingularObstructionOnItsActualHalfCyclesR3
import C30RSeatSpin.OriginalPhysicalTheDisjointActualSignedCollarOverlapOfTheDoubleFillsItsOwnNativeOneCyclesByRoomR2
import C30RSeatSpin.OriginalPhysicalTheSameCountedCollarCyclesGlueTheActualSpinComparisonsWithoutChoosingASphericalModelR2
import C30RSeatSpin.OriginalPhysicalSingularPrimitiveGivesOneSmoothMarkedLiftOfTheEntireOriginalAtlas
import C30RSeatSpin.OriginalPhysicalTheSameFiniteSignedHeightDoublePaysBothActualInwardPushesOfTheEntireOriginalAngularOverlapR2

/-! The finite signed physical double is the one fixed by its boundary
height. True original angular one-cycle fillings annihilate the overlap
obstruction, with both inward moves constructed from this same height.
The marked half lifts live on actual open restrictions only: no single
round chart covers a whole seam, and an ambient chart may cross it. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Convexity Tod4 SpinClifford PairedGeometry RestHarmonic SpinEnd SpinObstruction
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

universe u v w z
variable {S : Type u} {Ω : Type v} {I : Type w}
  [TopologicalSpace S] [T2Space S] [TopologicalSpace Ω] [CompactSpace Ω] [Fintype I]

theorem the_original_signed_finite_height_double_has_one_smooth_marked_spin_using_only_its_two_true_restrictions_and_the_same_physical_face_cycles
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
    let Pos : Set X := {x|0<s x}
    let Neg : Set X := {x|s x<0}
    ∀ (pn : Nonempty Pos) (nn : Nonempty Neg),
      letI : Nonempty Pos := pn
      letI : Nonempty Neg := nn
      ∀ (A : ActualSpatialMetricAtlas X) (o : RestActualSpatialClosedOrientedTwo A)
        (po : IsOpen Pos) (no : IsOpen Neg)
        (HP : ActualC30RMarkedSpinLift (A.restrictOpen Pos po))
        (HN : ActualC30RMarkedSpinLift (A.restrictOpen Neg no)),
      (∀p : Pos,∀y∈((A.restrictOpen Pos po).chart p).target,
        HP.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p.val y) (A.metric p.val y)) →
      (∀p : Neg,∀y∈((A.restrictOpen Neg no).chart p).target,
        HN.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p.val y) (A.metric p.val y)) →
      (∀p,SimplyConnectedSpace (A.chart p).source) →
      (∀p y,y∈(A.chart p).target→ o.sign p y*o.sign p y=1) →
      (∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i) →
      (∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) →
      (∀p q,ContDiffOn ℝ ∞ (A.transition p q)
        ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) →
      ∃ T : ActualC30RMarkedSpinLift A,∀p y,
        T.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y) := by
  intro b X s Pos Neg pn nn
  let _ : Nonempty Pos := pn
  let _ : Nonempty Neg := nn
  intro A o po no HP HN hmP hmN connected unit sym pos diff
  let Uplus : Set X := {x|-(1/2:ℝ)<s x}
  let Uminus : Set X := {x|s x<(1/2:ℝ)}
  obtain ⟨pOpen,nOpen,all,W,openW,disj,cover,J,p,n,⟨Hp⟩,⟨Hn⟩,read⟩ :=
    the_same_finite_material_collars_of_the_actual_height_double_pay_both_inward_halves_and_their_entire_disjoint_original_angular_overlap
      Y U uo L a ap small sep orig room radius
  have localFill (i : I) (z : NativeChain (W i) 1) (hz : nativeDel1 (W i) z=0) :
      ∃ c : NativeChain (W i) 2,nativeDel2 (W i) c=z := by
    let E := (J i).trans (Homeomorph.prodComm (Y i) (Ioo (-(1/2:ℝ)) (1/2)))
    let r₀ : Ioo (-(1/2:ℝ)) (1/2) := ⟨0,by norm_num⟩
    exact the_original_mod_two_fillings_of_the_same_actual_angle_pay_the_full_convex_radial_collar
      (convex_Ioo (𝕜:=ℝ) (-(1/2:ℝ)) (1/2)) E (E.symm (r₀,angle i)) (filled i) z hz
  have overlap (z : NativeChain X 1) (zin : z∈originalChainIn (Uplus∩Uminus) 1) (zc : nativeDel1 X z=0) :
      ∃ c∈originalChainIn (Uplus∩Uminus) 2,nativeDel2 X c=z :=
    the_actual_overlap_of_the_two_original_double_rooms_needs_only_the_true_componentwise_collar_one_cycle_fillings
      (Uplus∩Uminus) W openW disj cover localFill z zin zc
  obtain ⟨D⟩ := actual_original_complete_physical_atlas_supplies_its_genuine_singular_edge_and_triangle_choices
    (A:=A) (o:=o) unit sym pos diff
  let q := D.originalSingularSpinObstruction
  have qclosed (c : NativeChain X 3) : q (nativeDel3 X c)=0 :=
    D.the_original_singular_spin_obstruction_is_an_actual_mod_two_two_cocycle_on_all_genuine_tetrahedra
      unit sym pos diff c
  have qp (z : NativeChain X 2) (zi : z∈originalChainIn Pos 2) (zc : nativeDel2 X z=0) :
      q z=0 :=
    the_actual_open_half_restriction_spin_annuls_the_same_ambient_double_obstruction_even_when_an_original_chart_crosses_the_seam
      Pos po HP hmP D unit sym pos diff z zi zc
  have qn (z : NativeChain X 2) (zi : z∈originalChainIn Neg 2) (zc : nativeDel2 X z=0) :
      q z=0 :=
    the_actual_open_half_restriction_spin_annuls_the_same_ambient_double_obstruction_even_when_an_original_chart_crosses_the_seam
      Neg no HN hmN D unit sym pos diff z zi zc
  obtain ⟨β,exactQ⟩ :=
    the_one_physical_double_cocycle_is_exact_using_the_same_strict_half_vanishing_and_their_genuine_inward_pushes
      Uplus Uminus Pos Neg pOpen nOpen all p n Hp Hn overlap q qclosed qp qn
  exact the_actual_original_singular_spin_primitive_gives_one_smooth_marked_lift_of_the_entire_original_physical_frame_atlas
    D β exactQ connected unit sym pos diff

#print axioms the_original_signed_finite_height_double_has_one_smooth_marked_spin_using_only_its_two_true_restrictions_and_the_same_physical_face_cycles
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

