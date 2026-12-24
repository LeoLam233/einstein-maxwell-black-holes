import C30RSeatSpin.OriginalPhysicalCompactCutPaysItsTrueLocalOrientationOnEveryInteriorPoint
import C30RSeatSpin.OriginalPhysicalPointwiseRelativeClassesDetectTheirSameCompactSupportedClass

/-! The genuine mod-two fundamental class is assembled from local
nonbounding classes on real compact supports. Mod two, the one
nonzero local orientation is unique. The original relative
Mayer–Vietoris comparison glues the actual representatives; no
global abstract triangulation or choice of another physical cut. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {X I : Type*} [TopologicalSpace X]

def OriginalPhysicalTopOrientationOn (A : Set X) (z : NativeChain X 3) : Prop :=
  originalActualRelativeDegreeCycle Aᶜ 2 z ∧
    ∀ p∈A,¬originalActualRelativeDegreeNull ({p}ᶜ : Set X) 2 z

private theorem physicalTopOrientationDoubleZero {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext p
  exact (show ∀f : ZMod 2,f+f=0 by decide) _

theorem same_actual_genuine_relative_null_classes_add_in_their_unchanged_relative_set
    (B : Set X) (n : ℕ) (x y : NativeChain X (n+1))
    (hx : originalActualRelativeDegreeNull B n x) (hy : originalActualRelativeDegreeNull B n y) :
    originalActualRelativeDegreeNull B n (x+y) := by
  obtain ⟨u,hu⟩:=hx
  obtain ⟨v,hv⟩:=hy
  refine ⟨u+v,?_⟩
  change x+y+originalStandardDegreeBoundary X (n+1) (u+v)∈originalChainIn B (n+1)
  rw [map_add]
  have e : x+y+(originalStandardDegreeBoundary X (n+1) u+originalStandardDegreeBoundary X (n+1) v)=
      (x+originalStandardDegreeBoundary X (n+1) u)+(y+originalStandardDegreeBoundary X (n+1) v) := by ac_rfl
  rw [e]
  exact (originalChainIn B (n+1)).add_mem hu hv

theorem two_nonbounding_true_relative_three_cycles_agree_on_the_same_one_dimensional_mod_two_orientation_group
    (B : Set X) (G : OriginalRelativeThirdGenerator B) (x y : NativeChain X 3)
    (xc : originalActualRelativeDegreeCycle B 2 x) (yc : originalActualRelativeDegreeCycle B 2 y)
    (xn : ¬originalActualRelativeDegreeNull B 2 x) (yn : ¬originalActualRelativeDegreeNull B 2 y) :
    originalActualRelativeDegreeNull B 2 (x+y) := by
  change originalStandardDegreeBoundary X 2 x∈originalChainIn B 2 at xc
  change originalStandardDegreeBoundary X 2 y∈originalChainIn B 2 at yc
  rw [original_standard_degree_boundary_three_is_the_same_native_boundary] at xc yc
  obtain ⟨a,u,hu⟩:=G.spans x xc
  obtain ⟨b,v,hv⟩:=G.spans y yc
  have a1 : a=1 := by
    rcases (show ∀c : ZMod 2,c=0 ∨ c=1 by decide) a with a0|a1
    · rw [a0,zero_smul,add_zero] at hu
      exact (xn ⟨u,hu⟩).elim
    · exact a1
  have b1 : b=1 := by
    rcases (show ∀c : ZMod 2,c=0 ∨ c=1 by decide) b with b0|b1
    · rw [b0,zero_smul,add_zero] at hv
      exact (yn ⟨v,hv⟩).elim
    · exact b1
  rw [a1,one_smul] at hu
  rw [b1,one_smul] at hv
  have r := same_actual_genuine_relative_null_classes_add_in_their_unchanged_relative_set B 2 _ _ ⟨u,hu⟩ ⟨v,hv⟩
  have e : (x+G.cycle)+(y+G.cycle)=x+y := by
    calc
      _=(G.cycle+G.cycle)+(x+y) := by ac_rfl
      _=_ := by rw [physicalTopOrientationDoubleZero,zero_add]
  rwa [e] at r

theorem compatible_actual_top_orientation_chains_on_two_true_compact_supports_glue_to_one_actual_top_orientation_chain
    [T2Space X] [LocallyCompactSpace X] (A B : Set X) (ac : IsCompact A) (bc : IsCompact B)
    (h4 : ∀ D : Set X,IsCompact D→OriginalActualRelativeDegreeAllBound Dᶜ 3)
    (atPoint : ∀ p∈A∩B,Nonempty (OriginalRelativeThirdGenerator ({p}ᶜ : Set X)))
    (a b : NativeChain X 3) (ao : OriginalPhysicalTopOrientationOn A a) (bo : OriginalPhysicalTopOrientationOn B b) :
    ∃ z : NativeChain X 3,OriginalPhysicalTopOrientationOn (A∪B) z := by
  have I : IsCompact (A∩B) := ac.inter_right bc.isClosed
  have dz : originalActualRelativeDegreeCycle (A∩B)ᶜ 2 (a+b) := by
    change originalStandardDegreeBoundary X 2 (a+b)∈originalChainIn (A∩B)ᶜ 2
    rw [map_add]
    exact (originalChainIn (A∩B)ᶜ 2).add_mem
      (original_chain_inside_mono (compl_subset_compl.mpr inter_subset_left) ao.1)
      (original_chain_inside_mono (compl_subset_compl.mpr inter_subset_right) bo.1)
  have same : originalActualRelativeDegreeNull (A∩B)ᶜ 2 (a+b) := by
    apply a_true_relative_class_on_an_actual_compact_support_is_detected_by_all_its_same_pointwise_classes
      (A∩B) I 2 h4 (a+b) dz
    intro p hp
    obtain ⟨G⟩:=atPoint p hp
    exact two_nonbounding_true_relative_three_cycles_agree_on_the_same_one_dimensional_mod_two_orientation_group ({p}ᶜ : Set X) G a b
      (original_actual_relative_cycle_is_preserved_on_a_larger_true_relative_subspace (compl_subset_compl.mpr (singleton_subset_iff.mpr hp.1)) 2 a ao.1)
      (original_actual_relative_cycle_is_preserved_on_a_larger_true_relative_subspace (compl_subset_compl.mpr (singleton_subset_iff.mpr hp.2)) 2 b bo.1)
      (ao.2 p hp.1) (bo.2 p hp.2)
  rw [compl_inter] at same
  obtain ⟨z,zc,za,zb⟩:=compatible_actual_relative_classes_on_two_true_complements_glue_to_one_class_on_the_same_union_of_closed_supports
    Aᶜ Bᶜ ac.isClosed.isOpen_compl bc.isClosed.isOpen_compl 2 a b ao.1 bo.1 same
  rw [←compl_union] at zc
  refine ⟨z,zc,?_⟩
  rintro p (hp|hp) n
  · have r := original_actual_relative_filling_is_preserved_on_a_larger_true_relative_subspace
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hp)) 2 (z+a) za
    have O := same_actual_genuine_relative_null_classes_add_in_their_unchanged_relative_set ({p}ᶜ : Set X) 2 z (z+a) n r
    have ex : z+(z+a)=a := by rw [←add_assoc,physicalTopOrientationDoubleZero,zero_add]
    rw [ex] at O
    exact ao.2 p hp O
  · have r := original_actual_relative_filling_is_preserved_on_a_larger_true_relative_subspace
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hp)) 2 (z+b) zb
    have O := same_actual_genuine_relative_null_classes_add_in_their_unchanged_relative_set ({p}ᶜ : Set X) 2 z (z+b) n r
    have ex : z+(z+b)=b := by rw [←add_assoc,physicalTopOrientationDoubleZero,zero_add]
    rw [ex] at O
    exact bo.2 p hp O

theorem one_true_finite_cover_by_same_physically_oriented_compact_supports_pays_one_global_original_orientation_class
    [T2Space X] [LocallyCompactSpace X] (F : Finset I) (C : I→Set X) (cc : ∀ i,IsCompact (C i))
    (h4 : ∀ D : Set X,IsCompact D→OriginalActualRelativeDegreeAllBound Dᶜ 3)
    (atPoint : ∀ p∈F.sup C,Nonempty (OriginalRelativeThirdGenerator ({p}ᶜ : Set X)))
    (patch : ∀ i∈F,∃ z : NativeChain X 3,OriginalPhysicalTopOrientationOn (C i) z) :
    ∃ z : NativeChain X 3,OriginalPhysicalTopOrientationOn (F.sup C) z := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0,?_,?_⟩
    · change originalStandardDegreeBoundary X 2 0∈_
      rw [map_zero]
      exact (originalChainIn _ 2).zero_mem
    · intro p hp
      exact (show p∈(∅ : Set X) from hp).elim
  | @insert i F hi ih =>
    let D := F.sup C
    have dc : IsCompact D := the_true_finite_union_of_actual_compact_supports_is_compact F C cc
    have union : (insert i F).sup C=C i∪D := by
      calc
        _=C i ⊔ F.sup C := Finset.sup_insert
        _=_ := by ext p; rfl
    have pts (p : X) (hp : p∈D) := atPoint p (show p∈(insert i F).sup C by rw [union]; exact Or.inr hp)
    obtain ⟨a,ha⟩:=patch i (Finset.mem_insert_self _ _)
    obtain ⟨b,hb⟩:=ih pts (fun j hj=>patch j (Finset.mem_insert_of_mem hj))
    rw [union]
    exact compatible_actual_top_orientation_chains_on_two_true_compact_supports_glue_to_one_actual_top_orientation_chain
      (C i) D (cc i) dc h4 (fun p hp=>atPoint p (show p∈(insert i F).sup C by rw [union]; exact Or.inl hp.1)) a b ha hb

#print axioms two_nonbounding_true_relative_three_cycles_agree_on_the_same_one_dimensional_mod_two_orientation_group
#print axioms compatible_actual_top_orientation_chains_on_two_true_compact_supports_glue_to_one_actual_top_orientation_chain
#print axioms one_true_finite_cover_by_same_physically_oriented_compact_supports_pays_one_global_original_orientation_class
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
