import integration_tod3.SpinActualTheTrueSphericalTailIsThePunctureInItsOwnFilledCartesianChart
import Mathlib.Topology.Bases
import Mathlib.Geometry.Manifold.ChartedSpace

/-! The old closed-tail property separates every original event from
each new center. Together with the explicit original and cap chart
embeddings it gives the Hausdorff, second-countable, locally Euclidean
topology on the same filled orbit. No independent model of the old
orbit or its ends is chosen. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Metric Topology TopologicalSpace SpinClifford Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace ActualSpinOriginalEndFilling
variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T1Space B]
    (D : ActualSpinOriginalEndFilling X I B)

theorem secondCountableOfOldAndCapWindows [Countable I] [SecondCountableTopology X]
    [SecondCountableTopology B] : SecondCountableTopology D.Carrier := by
  let U : Option I→Set D.Carrier
    | none=>range D.old
    | some i=>range (D.cap i)
  letI : ∀ j,SecondCountableTopology (U j) := fun j=>by
    cases j with
    | none => exact D.old_openEmbedding.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
    | some i => exact (D.cap_openEmbedding i).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U:=U) (fun j=>?_ ) ?_
  · cases j with
    | none => exact D.old_openEmbedding.isOpen_range
    | some i => exact (D.cap_openEmbedding i).isOpen_range
  · apply eq_univ_of_forall
    intro x
    rcases D.covers_entire_carrier x with h|⟨i,hi⟩
    · exact mem_iUnion.mpr ⟨none,h⟩
    · exact mem_iUnion.mpr ⟨some i,hi⟩

theorem hausdorffFromGenuineOldAndNewSeparation [T2Space X]
    (mixed : ∀ x i,∃ O W : Set D.Carrier,
      IsOpen O ∧ IsOpen W ∧ D.old x∈O ∧ D.added i∈W ∧ Disjoint O W) :
    T2Space D.Carrier := by
  constructor
  intro p q ne
  cases p with
  | inl x =>
    cases q with
    | inl y =>
      obtain ⟨u,v,uo,vo,hx,hy,sep⟩:=t2_separation (show x≠y from fun e=>ne (congrArg D.old e))
      refine ⟨D.old '' u,D.old '' v,D.old_openEmbedding.isOpenMap u uo,D.old_openEmbedding.isOpenMap v vo,
        ⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,?_⟩
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ ⟨c,hc,ec⟩
      exact (Set.disjoint_left.mp sep) ha ((D.old_injective ec) ▸ hc)
    | inr i => exact mixed x i
  | inr i =>
    cases q with
    | inl x =>
      obtain ⟨O,W,ho,hw,hx,hi,d⟩:=mixed x i
      exact ⟨W,O,hw,ho,hi,hx,d.symm⟩
    | inr j =>
      exact ⟨range (D.cap i),range (D.cap j),(D.cap_openEmbedding i).isOpen_range,
        (D.cap_openEmbedding j).isOpen_range,⟨D.point,D.cap_center i⟩,⟨D.point,D.cap_center j⟩,
        D.distinct_caps_disjoint (fun e=>ne (congrArg D.added e))⟩

section Charted
variable [Nonempty X] [ChartedSpace B X]

def oldOpenPartial : OpenPartialHomeomorph X D.Carrier :=
  D.old_openEmbedding.toOpenPartialHomeomorph D.old

def capOpenPartial (i : I) : OpenPartialHomeomorph B D.Carrier :=
  letI : Nonempty B := ⟨D.point⟩
  (D.cap_openEmbedding i).toOpenPartialHomeomorph (D.cap i)

def nativeChart : D.Carrier→OpenPartialHomeomorph D.Carrier B
  | Sum.inl x=>D.oldOpenPartial.symm.trans (chartAt B x)
  | Sum.inr i=>(D.capOpenPartial i).symm

theorem actualChart_contains_center (z : D.Carrier) : z∈(D.nativeChart z).source := by
  cases z with
  | inl x =>
    have sx : x∈D.oldOpenPartial.source := by
      rw [show D.oldOpenPartial.source=univ from D.old_openEmbedding.toOpenPartialHomeomorph_source _]
      exact mem_univ x
    have fx : D.oldOpenPartial x=D.old x :=
      congrFun (D.old_openEmbedding.toOpenPartialHomeomorph_apply D.old) x
    rw [←show D.old x=Sum.inl x from rfl]
    change D.old x∈D.oldOpenPartial.target∩ D.oldOpenPartial.symm ⁻¹' (chartAt B x).source
    rw [←fx]
    exact ⟨D.oldOpenPartial.map_source sx,
      show D.oldOpenPartial.symm (D.oldOpenPartial x)∈(chartAt B x).source from
        (D.oldOpenPartial.left_inv sx).symm ▸ mem_chart_source B x⟩
  | inr i =>
    change D.added i∈(D.capOpenPartial i).target
    letI : Nonempty B := ⟨D.point⟩
    rw [show (D.capOpenPartial i).target=range (D.cap i) from (D.cap_openEmbedding i).toOpenPartialHomeomorph_target _]
    exact ⟨D.point,D.cap_center i⟩

def nativeFilledChartedSpace : ChartedSpace B D.Carrier where
  atlas := range D.nativeChart
  chartAt := D.nativeChart
  mem_chart_source := D.actualChart_contains_center
  chart_mem_atlas := fun x=>mem_range_self x

theorem original_chart_at_insertion (x : X) :
    (D.nativeChart (D.old x)) (D.old x)=chartAt B x x := by
  have hx : x∈D.oldOpenPartial.source := by
    rw [show D.oldOpenPartial.source=univ from D.old_openEmbedding.toOpenPartialHomeomorph_source _]
    exact mem_univ x
  have e : D.oldOpenPartial x=D.old x :=
    congrFun (D.old_openEmbedding.toOpenPartialHomeomorph_apply D.old) x
  change chartAt B x (D.oldOpenPartial.symm (D.old x))=_
  rw [←e,D.oldOpenPartial.left_inv hx]

theorem new_chart_reads_the_actual_old_punctured_coordinate (i : I) (x : D.tails i) :
    D.nativeChart (D.added i) (D.old x.val)=(D.polar i x).val := by
  letI : Nonempty B := ⟨D.point⟩
  let b := (D.polar i x).val
  have hx : b∈(D.capOpenPartial i).source := by
    rw [show (D.capOpenPartial i).source=univ from (D.cap_openEmbedding i).toOpenPartialHomeomorph_source _]
    exact mem_univ b
  have e : D.capOpenPartial i b=D.old x.val :=
    (congrFun ((D.cap_openEmbedding i).toOpenPartialHomeomorph_apply (D.cap i)) b).trans
      (D.cap_on_actual_end i x)
  change (D.capOpenPartial i).symm (D.old x.val)=b
  rw [←e,(D.capOpenPartial i).left_inv hx]

end Charted
end ActualSpinOriginalEndFilling

variable {X I : Type*} [TopologicalSpace X]

theorem actual_spin_the_same_physical_closed_tail_separates_each_real_old_orbit_from_its_own_added_cap_point
    (C : I→ActualTopologicalProductCollar X ActualEndUnitSphere) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X)))
    (x : X) (i : I) :
    let D := actualSpinPhysicallyFilledSphericalEnds C b hb sep
    ∃ O W : Set D.Carrier,IsOpen O ∧ IsOpen W ∧ D.old x∈O ∧ D.added i∈W ∧ Disjoint O W := by
  intro D
  classical
  let T (s : ℝ) : Set X := {v:X|∃h:v∈((C i).U : Set X),s≤((C i).coordinates ⟨v,h⟩).2.val}
  have tail : ∃s : ℝ,b i<s ∧ x∉ T s := by
    by_cases h : x∈((C i).U : Set X)
    · let r := ((C i).coordinates ⟨x,h⟩).2.val
      refine ⟨max (b i) r+1,lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one,?_⟩
      rintro ⟨h',hr⟩
      have e : ((C i).coordinates ⟨x,h'⟩).2.val=r := rfl
      rw [e] at hr
      exact (not_le_of_gt (lt_add_of_le_of_pos (le_max_right (b i) r) zero_lt_one)) hr
    · exact ⟨b i+1,lt_add_of_pos_right _ zero_lt_one,fun e=>h e.choose⟩
  obtain ⟨s,hs,hx⟩:=tail
  let R : ℝ := 1/(s-b i)
  have Rp : 0<R := one_div_pos.mpr (sub_pos.mpr hs)
  have tc : IsClosed (T s) := (C i).closedTail s ((hb i).trans hs)
  have capEq : D.old ⁻¹' (D.cap i '' closedBall (0:SpaceModel) R)=T s :=
    actual_spin_a_small_closed_cap_radius_reads_an_actual_cofinal_closed_end_of_the_same_physical_orbit
     C b hb sep i s hs
  refine ⟨D.old '' (T s)ᶜ,D.cap i '' ball (0:SpaceModel) R,D.old_openEmbedding.isOpenMap _ tc.isOpen_compl,
    (D.cap_openEmbedding i).isOpenMap _ isOpen_ball,⟨x,hx,rfl⟩,⟨0,mem_ball_self Rp,D.cap_center i⟩,?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,hv,rfl⟩ ⟨u,hu,uv⟩
  exact hv (show v∈T s from capEq ▸ ⟨u,ball_subset_closedBall hu,uv⟩)

theorem actual_spin_the_old_spherical_ends_make_their_own_filled_physical_orbit_hausdorff [T2Space X]
    (C : I→ActualTopologicalProductCollar X ActualEndUnitSphere) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) :
    T2Space (actualSpinPhysicallyFilledSphericalEnds C b hb sep).Carrier :=
  (actualSpinPhysicallyFilledSphericalEnds C b hb sep).hausdorffFromGenuineOldAndNewSeparation
    (actual_spin_the_same_physical_closed_tail_separates_each_real_old_orbit_from_its_own_added_cap_point C b hb sep)

#print axioms ActualSpinOriginalEndFilling.secondCountableOfOldAndCapWindows
#print axioms ActualSpinOriginalEndFilling.hausdorffFromGenuineOldAndNewSeparation
#print axioms ActualSpinOriginalEndFilling.new_chart_reads_the_actual_old_punctured_coordinate
#print axioms actual_spin_the_old_spherical_ends_make_their_own_filled_physical_orbit_hausdorff
end
end EMClassification.Tod3.SpinObstruction
