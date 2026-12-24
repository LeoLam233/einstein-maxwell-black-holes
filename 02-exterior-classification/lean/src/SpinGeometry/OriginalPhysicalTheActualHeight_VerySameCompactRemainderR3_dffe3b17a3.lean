import integration_tod3.SpinActualTheRealCompactFaceDoubleIsTheClosedTwoGraphsOfOneOriginalBoundaryDefiningHeight
import C30RSeatSpin.OriginalPhysicalTheSameHeterogeneousEndCutProducesItsProperSpinHeightAndExactNativeDepthGerms

/-! Transfer the truly unbounded ends to the actual noncompact double.
This is not the compact double used for a single truncated filling.
The two ends retain the same old radius and angle; closed deep tails
and compact remainders are read on the actual filled physical half. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinEnd
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

universe u v w
variable {X : Type u} {I : Type v} {Y : I→Type w}
  [TopologicalSpace X] [∀i,TopologicalSpace (Y i)]
  {b : X→ℝ}
local notation "B" => ActualSpinCompactHeightDouble b

private def originalDoubleTowardsHalf (s : Bool) (x : B) : ℝ :=
  if s then -(actualSpinSignedCompactHeightDouble b x) else actualSpinSignedCompactHeightDouble b x

private def originalDoubleHalfGraph (bn : ∀x,0≤b x) (s : Bool) (x : X) : B :=
  if s then actualSpinTrueCompactHeightDoubleReflection b (actualSpinOriginalToCompactHeightDouble b bn x)
  else actualSpinOriginalToCompactHeightDouble b bn x

private theorem originalDoubleTowardsHalf_continuous (s : Bool) :
    Continuous (originalDoubleTowardsHalf (b:=b) s) := by
  have c : Continuous (actualSpinSignedCompactHeightDouble b) :=
    continuous_snd.comp continuous_subtype_val
  cases s
  · exact c
  · exact c.neg

private theorem originalDoubleHalfGraph_continuous (bc : Continuous b) (bn : ∀x,0≤b x) (s : Bool) :
    Continuous (originalDoubleHalfGraph bn s) := by
  have c : Continuous (actualSpinOriginalToCompactHeightDouble b bn) :=
    continuous_subtype_val.comp (actualSpinOriginalClosedHalfOfTheTrueDouble b bc bn).continuous
  cases s
  · exact c
  · exact (actualSpinTrueCompactHeightDoubleReflection b).continuous.comp c

private theorem originalDoubleHalfGraph_project (bn : ∀x,0≤b x) (s : Bool) (x : X) :
    actualSpinProjectCompactHeightDouble b (originalDoubleHalfGraph bn s x)=x := by
  cases s <;> rfl

private theorem originalDoubleHalfGraph_depth (bn : ∀x,0≤b x) (s : Bool) (x : X) :
    originalDoubleTowardsHalf s (originalDoubleHalfGraph bn s x)=b x := by
  cases s
  · rfl
  · exact neg_neg (b x)

private theorem originalDoubleTowardsHalf_abs (s : Bool) (x : B) :
    |originalDoubleTowardsHalf s x|=b (actualSpinProjectCompactHeightDouble b x) := by
  cases s
  · exact x.property
  · exact (abs_neg x.val.2).trans x.property

private theorem originalDoubleHalfGraph_back (bn : ∀x,0≤b x) (s : Bool) (x : B)
    (hx : 0≤originalDoubleTowardsHalf s x) :
    originalDoubleHalfGraph bn s (actualSpinProjectCompactHeightDouble b x)=x := by
  have hex : originalDoubleTowardsHalf s x=b (actualSpinProjectCompactHeightDouble b x) :=
    (abs_of_nonneg hx).symm.trans (originalDoubleTowardsHalf_abs s x)
  apply Subtype.ext
  apply Prod.ext
  · cases s <;> rfl
  · cases s
    · exact hex.symm
    · change -(b (actualSpinProjectCompactHeightDouble b x))=x.val.2
      rw [←hex]
      exact neg_neg x.val.2

private theorem originalDoubleTowardsHalf_reflection (s : Bool) (x : B) :
    originalDoubleTowardsHalf (!s) (actualSpinTrueCompactHeightDoubleReflection b x)=
      originalDoubleTowardsHalf s x := by
  cases s
  · exact neg_neg x.val.2
  · rfl

def actualSpinTheOriginalUnboundedEndOnItsSignedGraph
    (bc : Continuous b) (bn : ∀x,0≤b x) {Z : Type*} [TopologicalSpace Z]
    (C : ActualTopologicalProductCollar X Z)
    (away : ∀x∈(C.U:Set X),0<b x) (s : Bool) :
    ActualTopologicalProductCollar B Z := by
  let q := actualSpinProjectCompactHeightDouble b
  let χ := originalDoubleHalfGraph bn s
  have qc : Continuous q := continuous_fst.comp continuous_subtype_val
  let W : TopologicalSpace.Opens B := ⟨{x | 0<originalDoubleTowardsHalf s x} ∩ q ⁻¹' (C.U:Set X),
    (isOpen_lt continuous_const (originalDoubleTowardsHalf_continuous s)).inter (C.U.isOpen.preimage qc)⟩
  let e : W≃ₜ C.U := {
    toFun := fun x=>⟨q x.val,x.property.2⟩
    invFun := fun y=>⟨χ y.val,
      ⟨by
          change 0<originalDoubleTowardsHalf s (originalDoubleHalfGraph bn s y.val)
          rw [originalDoubleHalfGraph_depth]
          exact away y.val y.property,
        by
          change actualSpinProjectCompactHeightDouble b (originalDoubleHalfGraph bn s y.val)∈(C.U:Set X)
          rw [originalDoubleHalfGraph_project]
          exact y.property⟩⟩
    left_inv := fun x=>Subtype.ext (originalDoubleHalfGraph_back bn s x.val x.property.1.le)
    right_inv := fun y=>Subtype.ext (originalDoubleHalfGraph_project bn s y.val)
    continuous_toFun := (qc.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((originalDoubleHalfGraph_continuous bc bn s).comp continuous_subtype_val).subtype_mk _ }
  refine {U:=W,lower:=C.lower,coordinates:=e.trans C.coordinates,closedTail:=?_}
  intro r hr
  let old := {x:X|∃hx:x∈(C.U:Set X),r≤((C.coordinates ⟨x,hx⟩).2.val)}
  change IsClosed {x:B|∃hx:x∈(W:Set B),r≤((C.coordinates ⟨q x,hx.2⟩).2.val)}
  have eclosed : {x:B|∃hx:x∈(W:Set B),r≤((C.coordinates ⟨q x,hx.2⟩).2.val)} =
      {x:B|0≤originalDoubleTowardsHalf s x} ∩ q ⁻¹' old := by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      have positive : 0<originalDoubleTowardsHalf s x := hx.1
      exact ⟨positive.le,⟨hx.2,h⟩⟩
    · rintro ⟨h,⟨qx,hr⟩⟩
      have dia : originalDoubleTowardsHalf s x=b (q x) :=
        (abs_of_nonneg h).symm.trans (originalDoubleTowardsHalf_abs s x)
      have positive : 0<originalDoubleTowardsHalf s x := by rw [dia];exact away (q x) qx
      exact ⟨⟨positive,qx⟩,hr⟩
  rw [eclosed]
  exact (isClosed_le continuous_const (originalDoubleTowardsHalf_continuous s)).inter
    ((C.closedTail r hr).preimage qc)

theorem actual_spin_the_two_lifted_physical_end_charts_read_the_same_original_radius_and_angle
    (bc : Continuous b) (bn : ∀x,0≤b x) {Z : Type*} [TopologicalSpace Z]
    (C : ActualTopologicalProductCollar X Z) (away : ∀x∈(C.U:Set X),0<b x)
    (s : Bool) (x : B) (hx : x∈((actualSpinTheOriginalUnboundedEndOnItsSignedGraph bc bn C away s).U : Set B)) :
    (actualSpinTheOriginalUnboundedEndOnItsSignedGraph bc bn C away s).coordinates ⟨x,hx⟩ =
      C.coordinates ⟨actualSpinProjectCompactHeightDouble b x,hx.2⟩ := rfl

theorem actual_spin_the_actual_height_double_projects_properly_onto_its_one_filled_original_half
    (bc : Continuous b) (bn : ∀x,0≤b x) (K : Set X) (Kc : IsCompact K) :
    IsCompact (actualSpinProjectCompactHeightDouble b ⁻¹' K) := by
  have e : actualSpinProjectCompactHeightDouble b ⁻¹' K =
      originalDoubleHalfGraph bn false '' K ∪ originalDoubleHalfGraph bn true '' K := by
    ext x
    constructor
    · intro hx
      by_cases s : 0≤actualSpinSignedCompactHeightDouble b x
      · exact Or.inl ⟨actualSpinProjectCompactHeightDouble b x,hx,originalDoubleHalfGraph_back bn false x s⟩
      · exact Or.inr ⟨actualSpinProjectCompactHeightDouble b x,hx,originalDoubleHalfGraph_back bn true x
          (by change 0≤ -(actualSpinSignedCompactHeightDouble b x);exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge s)))⟩
    · rintro (⟨w,hw,rfl⟩|⟨w,hw,rfl⟩)
      · change actualSpinProjectCompactHeightDouble b (originalDoubleHalfGraph bn false w)∈K
        rwa [originalDoubleHalfGraph_project]
      · change actualSpinProjectCompactHeightDouble b (originalDoubleHalfGraph bn true w)∈K
        rwa [originalDoubleHalfGraph_project]
  rw [e]
  exact (Kc.image (originalDoubleHalfGraph_continuous bc bn false)).union
    (Kc.image (originalDoubleHalfGraph_continuous bc bn true))

theorem actual_spin_the_real_untruncated_double_has_its_labelled_unbounded_physical_ends_and_exact_same_true_compact_complement
    (bc : Continuous b) (bn : ∀x,0≤b x)
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (away : ∀i,∀x∈((C i).U:Set X),0<b x)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) :
    let q := actualSpinProjectCompactHeightDouble b
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let G := fun k : Bool×I=>actualSpinTheOriginalUnboundedEndOnItsSignedGraph bc bn (C k.2) (away k.2) k.1
    let flip : Bool×I→Bool×I := fun k=>(!k.1,k.2)
    Pairwise (fun k l=>Disjoint ((G k).U:Set B) ((G l).U:Set B)) ∧
    (∀ k x,(ρ x∈(G (flip k)).U↔x∈(G k).U) ∧
      actualSpinRawOriginalCollarClock (G (flip k)) (ρ x)=actualSpinRawOriginalCollarClock (G k) x) ∧
    ∀ (d : I→ℝ) (J : Finset I),
      let K := originalDistinctAngularEndCut C d J
      let D := originalDistinctAngularEndCut G (fun k=>d k.2) ((Finset.univ : Finset Bool).product J)
      D=q ⁻¹' K ∧ (IsCompact K→IsCompact D) := by
  intro q ρ G flip
  have qρ (x : B) : q (ρ x)=q x := rfl
  have mem k x : x∈(G k).U↔0<originalDoubleTowardsHalf k.1 x ∧ q x∈(C k.2).U := Iff.rfl
  constructor
  · intro k l ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hp,h⟩:=(mem k x).mp hx
    obtain ⟨rp,r⟩:=(mem l x).mp hy
    by_cases ei:k.2=l.2
    · have si : k.1≠l.1 := fun es=>ne (Prod.ext es ei)
      rcases k with ⟨p,i⟩
      rcases l with ⟨o,j⟩
      cases p <;> cases o
      · exact si rfl
      · exact (not_lt_of_ge hp.le) (neg_pos.mp rp)
      · exact (not_lt_of_ge rp.le) (neg_pos.mp hp)
      · exact si rfl
    · exact Set.disjoint_left.mp (sep ei) h r
  constructor
  · intro k x
    have d : ρ x∈(G (flip k)).U↔x∈(G k).U := by
      rw [mem,mem,qρ]
      change (0<originalDoubleTowardsHalf (!k.1) (ρ x) ∧ q x∈(C k.2).U) ↔ _
      rw [originalDoubleTowardsHalf_reflection]
    refine ⟨d,?_⟩
    by_cases hx : x∈(G k).U
    · have hr := d.mpr hx
      rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hr,
        actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hx,
        actual_spin_the_two_lifted_physical_end_charts_read_the_same_original_radius_and_angle,
        actual_spin_the_two_lifted_physical_end_charts_read_the_same_original_radius_and_angle]
      change ((C k.2).coordinates ⟨q (ρ x),hr.2⟩).2.val=((C k.2).coordinates ⟨q x,hx.2⟩).2.val
      rfl
    · have hr : ρ x∉(G (flip k)).U := fun h=>hx (d.mp h)
      have hL : ρ x ∉ ((G (flip k)).U : Set B) := hr
      have hR : x ∉ ((G k).U : Set B) := hx
      unfold actualSpinRawOriginalCollarClock
      rw [dif_neg hL,dif_neg hR]
  intro d J K D
  have eq : D=q ⁻¹' K := by
    ext x
    constructor
    · intro h i hi xi
      have poss : 0< b (q x) := away i (q x) xi
      have ss := originalDoubleTowardsHalf_abs false x
      have nz : actualSpinSignedCompactHeightDouble b x≠0 := by
        intro z
        change |actualSpinSignedCompactHeightDouble b x|=b (q x) at ss
        rw [z,abs_zero] at ss
        exact (ne_of_gt poss) ss.symm
      by_cases signs : 0<actualSpinSignedCompactHeightDouble b x
      · have inD : (false,i)∈((Finset.univ : Finset Bool).product J) :=
          Finset.mem_product.mpr ⟨Finset.mem_univ _,hi⟩
        have xW : x∈(G (false,i)).U := (mem _ x).mpr ⟨signs,xi⟩
        exact h (false,i) inD xW
      · have inD : (true,i)∈((Finset.univ : Finset Bool).product J) :=
          Finset.mem_product.mpr ⟨Finset.mem_univ _,hi⟩
        have xW : x∈(G (true,i)).U :=
          (mem _ x).mpr ⟨neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt signs) nz),xi⟩
        exact h (true,i) inD xW
    · intro h i hi xi
      exact h i.2 (Finset.mem_product.mp hi).2 xi.2
  refine ⟨eq,?_⟩
  intro kc
  rw [eq]
  exact actual_spin_the_actual_height_double_projects_properly_onto_its_one_filled_original_half bc bn K kc

#print axioms actualSpinTheOriginalUnboundedEndOnItsSignedGraph
#print axioms actual_spin_the_two_lifted_physical_end_charts_read_the_same_original_radius_and_angle
#print axioms actual_spin_the_actual_height_double_projects_properly_onto_its_one_filled_original_half
#print axioms actual_spin_the_real_untruncated_double_has_its_labelled_unbounded_physical_ends_and_exact_same_true_compact_complement
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
