import integration_tod3.SpinActualSimplyConnectedUnionFromLocallyConstantSubpathTransportWithoutTriangulation
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-! Produce the topology on the very same Euclidean unit sphere used
by physical end angles. The antipodal stereographic charts have
Euclidean targets; their actual intersection in one of them is the
plane with one marked point removed. The two-open local path
transport theorem then supplies simple connectivity without choosing
extra paths, cuts, or spin data on the sphere. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Metric Topology
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8200000

theorem actual_spin_a_true_cartesian_puncture_of_dimension_at_least_two_is_path_connected
    (n : ℕ) (n₂ : 2≤n) (p : EuclideanSpace ℝ (Fin n)) :
    IsPathConnected ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n))=n := finrank_euclideanSpace_fin
  have r : 1<Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [←Module.finrank_eq_rank,dim]
    exact_mod_cast (show 1<n from lt_of_lt_of_le (by decide) n₂)
  exact isPathConnected_compl_singleton_of_one_lt_rank r p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualSpinTheTrueStereographicWindowHomeomorphism
    (n : ℕ) [Fact (Module.finrank ℝ E=n+1)] (p : sphere (0:E) 1) :
    ((stereographic' n p).source) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  ((stereographic' n p).toHomeomorphSourceTarget.trans
    (Homeomorph.setCongr (stereographic'_target p))).trans (Homeomorph.Set.univ _)

theorem actual_spin_simple_connectivity_of_the_true_angular_sphere_with_its_two_real_stereographic_windows
    (n : ℕ) (n₂ : 2≤n) [Fact (Module.finrank ℝ E=n+1)] (p : sphere (0:E) 1) :
    SimplyConnectedSpace (sphere (0:E) 1) := by
  let Y := sphere (0:E) 1
  let A : Set Y := (stereographic' n p).source
  let B : Set Y := (stereographic' n (-p)).source
  have hA : A=({p}ᶜ : Set Y) := stereographic'_source p
  have hB : B=({-p}ᶜ : Set Y) := stereographic'_source (-p)
  have ne : p≠-p := ne_neg_of_mem_unit_sphere ℝ p
  let e : A ≃ₜ EuclideanSpace ℝ (Fin n) := actualSpinTheTrueStereographicWindowHomeomorphism n p
  let e' : B ≃ₜ EuclideanSpace ℝ (Fin n) := actualSpinTheTrueStereographicWindowHomeomorphism n (-p)
  letI : ContractibleSpace (univ : Set (EuclideanSpace ℝ (Fin n))) :=
    (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin n)))).contractibleSpace (show (univ : Set (EuclideanSpace ℝ (Fin n))).Nonempty from ⟨0,mem_univ _⟩)
  letI : ContractibleSpace (EuclideanSpace ℝ (Fin n)) := (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n))).symm.toHomotopyEquiv.contractibleSpace
  have scA : IsSimplyConnected A := e.toHomotopyEquiv.simplyConnectedSpace
  have scB : IsSimplyConnected B := e'.toHomotopyEquiv.simplyConnectedSpace
  have ao : IsOpen A := (stereographic' n p).open_source
  have bo : IsOpen B := (stereographic' n (-p)).open_source
  have cover : A∪B=univ := by
    apply eq_univ_of_forall
    intro v
    by_cases vp : v=p
    · right
      rw [hB,mem_compl_iff,mem_singleton_iff,vp]
      exact ne
    · left
      rw [hA,mem_compl_iff,mem_singleton_iff]
      exact vp
  let m : A := ⟨-p,by rw [hA,mem_compl_iff,mem_singleton_iff];exact ne.symm⟩
  let V : Set A := Subtype.val ⁻¹' B
  have written : e '' V=({e m}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [mem_compl_iff,mem_singleton_iff]
      intro h
      have q := congrArg Subtype.val (e.injective h)
      have hv' : v.val∈B := hv
      rw [hB,mem_compl_iff,mem_singleton_iff] at hv'
      exact hv' q
    · intro h
      let v := e.symm z
      have vB : v.val∈B := by
        rw [hB,mem_compl_iff,mem_singleton_iff]
        intro q
        have eq : v=m := Subtype.ext q
        exact (show z≠e m from h) ((e.apply_symm_apply z).symm.trans (congrArg e eq))
      exact ⟨v,vB,e.apply_symm_apply z⟩
  have pathV : IsPathConnected V := e.isPathConnected_image.mp
    (written.symm ▸ actual_spin_a_true_cartesian_puncture_of_dimension_at_least_two_is_path_connected n n₂ (e m))
  let i : A→Y := Subtype.val
  have overlapEq : i '' V=A∩B := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,hv⟩
    · rintro ⟨za,zb⟩
      exact ⟨⟨z,za⟩,zb,rfl⟩
  have overlap : IsPathConnected (A∩B) := overlapEq ▸ pathV.image (show Continuous i from continuous_subtype_val)
  exact actual_spin_two_open_simply_connected_sets_with_connected_overlap_make_their_entire_union_simply_connected
    ao bo cover scA scB overlap

#print axioms actual_spin_a_true_cartesian_puncture_of_dimension_at_least_two_is_path_connected
#print axioms actual_spin_simple_connectivity_of_the_true_angular_sphere_with_its_two_real_stereographic_windows
end
end EMClassification.Tod3.SpinObstruction
