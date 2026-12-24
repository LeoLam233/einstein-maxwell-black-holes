import C30RSeatSpin.OriginalTruncatedCoreBoundarySphereChainDecomposition
import integration_tod3.SpinActualEveryFiniteFamilyOfOriginalCollarsStronglyRetractsSimultaneouslyToTheTrueCore

/-! The same genuine boundary spheres already used for the physical
frame tests also fill every actual boundary one-cycle. The same
simultaneous original collar clamp sends the strict exterior back
to these literal cut spheres. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Convexity Function
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

open Lean in
macro "exactNativeBoundaryProof%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalTruncatedCoreBoundarySphereChainDecomposition 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

variable {X A I : Type*} [TopologicalSpace X] [TopologicalSpace A] [T2Space X] [CompactSpace A]

variable (C : I→ActualTopologicalProductCollar X A) (b : I→ℝ) (hb : ∀ i,(C i).lower<b i)
variable (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)

local notation "K" => (Set.Elem (actualCollarTruncationCore C b J))
local notation "B" => (Set.Elem (nativeActualCoreBoundary C b J))

private def nativeCoreSphereVertexRead (i : J) : NativeVertices B→ₗ[ZMod 2] NativeVertices A := by
  classical
  exact Finsupp.lsum (ZMod 2) (fun p=>LinearMap.toSpanSingleton (ZMod 2) (NativeVertices A)
    (if h : p∈(exactNativeBoundaryProof% boundaryPatch) C b J i then
      Finsupp.single (((C i.val).coordinates ⟨p.val.val,h⟩).1) 1
    else 0))

private theorem nativeCoreSphereVertexRead_yes (i : J) (x : B) (h : x∈(exactNativeBoundaryProof% boundaryPatch) C b J i) :
    nativeCoreSphereVertexRead C b J i (Finsupp.single x 1)=Finsupp.single (((C i.val).coordinates ⟨x.val.val,h⟩).1) 1 := by
  rw [nativeCoreSphereVertexRead,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one,dif_pos h]

private theorem nativeCoreSphereVertexRead_no (i : J) (x : B) (h : x∉(exactNativeBoundaryProof% boundaryPatch) C b J i) :
    nativeCoreSphereVertexRead C b J i (Finsupp.single x 1)=0 := by
  rw [nativeCoreSphereVertexRead,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one,dif_neg h]

include hb sep in
private theorem nativeCoreSphereRead_ownFirstBoundary (i : J) (z : NativeChain B 1) :
    nativeDel1 A (nativeCoreSphereRead C b J i 1 z)=nativeCoreSphereVertexRead C b J i (nativeDel1 B z) := by
  classical
  have E : (nativeDel1 A).comp (nativeCoreSphereRead C b J i 1)=
      (nativeCoreSphereVertexRead C b J i).comp (nativeDel1 B) := by
    apply Finsupp.lhom_ext
    intro s t
    have q : Finsupp.single s t=t • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [q,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeDel1_on_pointed_simplex,map_sub]
    by_cases H : ∀ x,s x∈(exactNativeBoundaryProof% boundaryPatch) C b J i
    · rw [(exactNativeBoundaryProof% sphereRead_generator_yes) C b J i s H,nativeDel1_on_pointed_simplex]
      rw [nativeCoreSphereVertexRead_yes C b J i _ (H (StdSimplex.single 1)),
        nativeCoreSphereVertexRead_yes C b J i _ (H (StdSimplex.single 0))]
      rfl
    · have miss (x : NativeSimplex 1) : s x∉(exactNativeBoundaryProof% boundaryPatch) C b J i := by
        intro hi
        obtain ⟨j,hj,_⟩:=(exactNativeBoundaryProof% simplex_uses_its_own_single_patch) C b hb sep J s
        have e : j=i := by
          by_contra ne
          exact Set.disjoint_left.mp ((exactNativeBoundaryProof% boundaryPatch_disjoint) C b sep J ne) (hj x) hi
        exact H (e ▸ hj)
      rw [(exactNativeBoundaryProof% sphereRead_generator_no) C b J i s H,map_zero,
        nativeCoreSphereVertexRead_no C b J i _ (miss (StdSimplex.single 1)),
        nativeCoreSphereVertexRead_no C b J i _ (miss (StdSimplex.single 0)),sub_zero]
  exact LinearMap.congr_fun E z

include hb sep in
theorem every_actual_one_cycle_of_the_same_original_finite_boundary_bounds_on_its_own_original_spheres
    [SimplyConnectedSpace A] (z : NativeChain B 1) (hz : nativeDel1 B z=0) :
    ∃ w : NativeChain B 2,nativeDel2 B w=z := by
  classical
  have single (i : J) :
      ∃ v : NativeChain A 2,nativeDel2 A v=nativeCoreSphereRead C b J i 1 z := by
    apply native_mod_two_one_cycles_bound
    rw [nativeCoreSphereRead_ownFirstBoundary C b hb sep J i z,hz,map_zero]
  choose v hv using single
  refine ⟨∑ i : J,nativeChainPush (nativeCoreSphereInclusion C b hb sep J i) 2 (v i),?_⟩
  rw [map_sum]
  calc
    _ = ∑i : J,nativeChainPush (nativeCoreSphereInclusion C b hb sep J i) 1 (nativeCoreSphereRead C b J i 1 z) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [nativeDel2_push,hv i]
    _ = z := ((exactNativeBoundaryProof% all_boundary_chains_are_sums_of_their_exact_angular_readings) C b hb sep J z).symm

include hb sep in
theorem the_actual_simultaneous_clamp_of_the_original_finite_cut_fixes_the_whole_cut_and_sends_its_strict_exterior_back_to_its_own_physical_boundary :
    ∃ r : C(X,K), (∀ x : K,r x.val=x) ∧
      MapsTo r (actualCollarTruncationCore C b J)ᶜ (nativeActualCoreBoundary C b J) := by
  classical
  obtain ⟨r,formula,rfix,_⟩:=
    actual_spin_finite_original_physical_collars_strongly_retract_to_the_same_marked_core_point C b hb sep J
  refine ⟨r,rfix,?_⟩
  intro x hx
  have h : ¬∀ i∈J,∀ h : x∈(C i).U,((C i).coordinates ⟨x,h⟩).2.val≤b i := hx
  push_neg at h
  obtain ⟨i,hi,hit,big⟩:=h
  have ex : ∃j∈J,x∈(C j).U := ⟨i,hi,hit⟩
  have atI : ex.choose=i := by
    by_contra ne
    exact Set.disjoint_left.mp (sep ne) ex.choose_spec.2 hit
  have same : (r x).val=(C i).clampToCore (b i) (hb i) x := by
    rw [formula,actualSpinOriginalSimultaneousCutoffPoint,dite_eq_left ex]
    simp only [atI]
  let q := (C i).coordinates ⟨x,hit⟩
  have rad : (C i).collarClampCoordinates (b i) (hb i) q=(q.1,⟨b i,hb i⟩) := by
    refine Prod.ext (by rfl) ?_
    apply Subtype.ext
    exact min_eq_right big.le
  have phys : (r x).val=((C i).coordinates.symm (q.1,⟨b i,hb i⟩)).val := by
    rw [same,(C i).clamp_formula_inside (b i) (hb i) x hit,rad]
  exact (native_core_boundary_membership_is_an_original_cut_sphere C b hb sep J (r x)).2
    ⟨i,hi,q.1,phys.symm⟩

#print axioms every_actual_one_cycle_of_the_same_original_finite_boundary_bounds_on_its_own_original_spheres
#print axioms the_actual_simultaneous_clamp_of_the_original_finite_cut_fixes_the_whole_cut_and_sends_its_strict_exterior_back_to_its_own_physical_boundary
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
