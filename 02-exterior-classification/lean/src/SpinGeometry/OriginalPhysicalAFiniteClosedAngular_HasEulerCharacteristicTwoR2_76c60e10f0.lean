import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.ZMod.Basic

/-! The finite closed-surface calculation used after the physical
incidence is registered. Vertex and face connectivity are separate.
A genuine edge has the two specified face incidences and edge signs are
exact precisely when that same face coboundary vanishes. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {K V E F : Type*} [Field K]

def nativeAngularScalarUnit {J K : Type*} [DecidableEq J] [Zero K] [One K] (i : J) : J→K :=
  fun j=>if j=i then 1 else 0

@[simp] theorem nativeAngularScalarUnit_same {J K : Type*} [DecidableEq J] [Zero K] [One K]
    (i : J) : (nativeAngularScalarUnit i i : K)=1 := by simp [nativeAngularScalarUnit]

theorem nativeAngularScalarUnit_of_ne {J K : Type*} [DecidableEq J] [Zero K] [One K] {i j : J}
    (ne : j≠i) : (nativeAngularScalarUnit i j : K)=0 := by simp [nativeAngularScalarUnit,ne]



def nativeFiniteAngularWalkRelation {P : Type*} (a b : E→P) : P→P→Prop :=
  fun u v=>∃ e,a e=u ∧ b e=v

def nativeFiniteAngularVertexCoboundary (a b : E→V) : (V→K) →ₗ[K] (E→K) where
  toFun u e := u (b e)-u (a e)
  map_add' u v := by
    funext e
    change (u (b e)+v (b e))-(u (a e)+v (a e))=(u (b e)-u (a e))+(v (b e)-v (a e))
    ring
  map_smul' r u := by
    funext e
    change r*u (b e)-r*u (a e)=r*(u (b e)-u (a e))
    ring

variable [Fintype E] [Fintype F] [DecidableEq F]

def nativeFiniteAngularFaceCoboundary (a b : E→F) : (E→K) →ₗ[K] (F→K) where
  toFun u := ∑ e,u e • (nativeAngularScalarUnit (b e)-nativeAngularScalarUnit (a e))
  map_add' u v := by
    change (∑ e,(u e+v e) • (nativeAngularScalarUnit (b e)-nativeAngularScalarUnit (a e)))=_
    simp only [add_smul,Finset.sum_add_distrib]
  map_smul' r u := by
    change (∑ e,(r*u e) • (nativeAngularScalarUnit (b e)-nativeAngularScalarUnit (a e)))=_
    simp_rw [←smul_smul,←Finset.smul_sum]
    rfl

def nativeFiniteAngularFaceTotal : (F→K) →ₗ[K] K where
  toFun u := ∑ p,u p
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' r u := by
    change (∑ p,r*u p)=r*(∑ p,u p)
    rw [Finset.mul_sum]

private theorem actual_finite_wire_walks_keep_every_same_reading_that_agrees_on_its_two_endpoints
    {P A : Type*} (a b : E→P) (read : P→A)
    (edge : ∀ e,read (a e)=read (b e)) :
    ∀ {x y},Relation.EqvGen (nativeFiniteAngularWalkRelation a b) x y → read x=read y := by
  intro x y h
  induction h with
  | rel x y r =>
    obtain ⟨e,hx,hy⟩ := r
    rw [←hx,←hy]
    exact edge e
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans k

private theorem actual_connected_wire_incidence_has_only_constant_vertex_zero_modes
    [Fintype V] [Nonempty V] (a b : E→V)
    (connected : ∀ u v,Relation.EqvGen (nativeFiniteAngularWalkRelation a b) u v) :
    Module.finrank K (nativeFiniteAngularVertexCoboundary (K:=K) a b).ker=1 := by
  let A := nativeFiniteAngularVertexCoboundary (K:=K) a b
  let v₀ : V := Classical.choice inferInstance
  have constant (u : A.ker) (v : V) : u.val v₀=u.val v := by
    apply actual_finite_wire_walks_keep_every_same_reading_that_agrees_on_its_two_endpoints a b u.val ?_
      (connected v₀ v)
    intro e
    have h := congrFun (LinearMap.mem_ker.mp u.property) e
    change u.val (b e)-u.val (a e)=0 at h
    exact (sub_eq_zero.mp h).symm
  let lift (r : K) : A.ker := ⟨fun _=>r,LinearMap.mem_ker.mpr (by funext e; exact sub_self r)⟩
  let C : K ≃ₗ[K] A.ker :=
    { toEquiv := ⟨lift,fun u=>u.val v₀,fun _=>rfl,
        fun u=>Subtype.ext (funext (constant u))⟩
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  exact C.finrank_eq.symm.trans (Module.finrank_self K)

private theorem actual_face_column_is_the_true_difference_of_its_two_adjacent_face_units
    [DecidableEq E] (a b : E→F) (e : E) :
    nativeFiniteAngularFaceCoboundary (K:=K) a b (nativeAngularScalarUnit e)=
      nativeAngularScalarUnit (b e)-nativeAngularScalarUnit (a e) := by
  change (∑ f,((nativeAngularScalarUnit e f : K)) • (nativeAngularScalarUnit (b f)-nativeAngularScalarUnit (a f)))=_
  rw [Finset.sum_eq_single e]
  · rw [nativeAngularScalarUnit_same,one_smul]
  · intro f _ h
    rw [nativeAngularScalarUnit_of_ne h,zero_smul]
  · simp

private theorem actual_face_unit_total_is_one (x : F) :
    nativeFiniteAngularFaceTotal (K:=K) (nativeAngularScalarUnit x)=1 := by
  change (∑ p,(nativeAngularScalarUnit x p : K))=1
  rw [Finset.sum_eq_single x]
  · exact nativeAngularScalarUnit_same _
  · intro p _ h
    exact nativeAngularScalarUnit_of_ne h
  · simp

private theorem actual_connected_dual_face_incidence_spans_exactly_the_zero_total_face_weights
    [Nonempty F] [DecidableEq E] (a b : E→F)
    (connected : ∀ p q,Relation.EqvGen (nativeFiniteAngularWalkRelation a b) p q) :
    (nativeFiniteAngularFaceCoboundary (K:=K) a b).range=(nativeFiniteAngularFaceTotal (K:=K)).ker := by
  let B := nativeFiniteAngularFaceCoboundary (K:=K) a b
  let total := nativeFiniteAngularFaceTotal (K:=K) (F:=F)
  let basic (p : F) : F→K := nativeAngularScalarUnit p
  have pair {x y : F} (h : Relation.EqvGen (nativeFiniteAngularWalkRelation a b) x y) :
      basic y-basic x∈B.range := by
    induction h with
    | rel x y h =>
      obtain ⟨e,hx,hy⟩ := h
      rw [←hx,←hy]
      exact ⟨nativeAngularScalarUnit e,actual_face_column_is_the_true_difference_of_its_two_adjacent_face_units a b e⟩
    | refl x =>
      rw [sub_self]
      exact B.range.zero_mem
    | symm x y _ span =>
      rw [←neg_sub]
      exact B.range.neg_mem span
    | trans x y z _ _ p q =>
      have e : basic z-basic x=(basic z-basic y)+(basic y-basic x) := by abel
      rw [e]
      exact B.range.add_mem q p
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    change total (∑ e,u e • (basic (b e)-basic (a e)))=0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [LinearMap.map_smul,map_sub,actual_face_unit_total_is_one,actual_face_unit_total_is_one,sub_self,smul_zero]
  · intro u uh
    let p₀ : F := Classical.choice inferInstance
    have span : (∑ p,u p • (basic p-basic p₀))∈B.range :=
      Submodule.sum_mem _ (fun p _=>B.range.smul_mem (u p) (pair (connected p₀ p)))
    have hTotal : ∑ p,u p=0 := LinearMap.mem_ker.mp uh
    have first : (∑ p,u p • basic p)=u := by
      funext p
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · change u p*(nativeAngularScalarUnit p p : K)=u p
        rw [nativeAngularScalarUnit_same,mul_one]
      · intro q _ h
        change u q*(nativeAngularScalarUnit q p : K)=0
        rw [nativeAngularScalarUnit_of_ne h.symm,mul_zero]
      · simp
    simp_rw [smul_sub] at span
    rw [Finset.sum_sub_distrib,first,←Finset.sum_smul,hTotal,zero_smul,sub_zero] at span
    exact span

private theorem actual_finite_face_total_map_is_surjective [Nonempty F] :
    Surjective (nativeFiniteAngularFaceTotal (K:=K) (F:=F)) := by
  intro x
  let p₀ : F := Classical.choice inferInstance
  refine ⟨x • nativeAngularScalarUnit p₀,?_⟩
  rw [LinearMap.map_smul,actual_face_unit_total_is_one,smul_eq_mul,mul_one]

theorem the_same_closed_angular_incidence_with_connected_primal_and_dual_walks_and_exact_edge_signs_has_euler_two
    [Fintype V] [Nonempty V] [Nonempty F] [DecidableEq E]
    (a b : E→V) (c d : E→F)
    (connectedVertices : ∀ u v,Relation.EqvGen (nativeFiniteAngularWalkRelation a b) u v)
    (connectedFaces : ∀ u v,Relation.EqvGen (nativeFiniteAngularWalkRelation c d) u v)
    (allExact : ∀ s : E→K,nativeFiniteAngularFaceCoboundary c d s=0↔
      ∃ h : V→K,nativeFiniteAngularVertexCoboundary a b h=s) :
    Fintype.card V+Fintype.card F=Fintype.card E+2 := by
  classical
  let A := nativeFiniteAngularVertexCoboundary (K:=K) a b
  let B := nativeFiniteAngularFaceCoboundary (K:=K) c d
  let total := nativeFiniteAngularFaceTotal (K:=K) (F:=F)
  have kerA : Module.finrank K A.ker=1 :=
    actual_connected_wire_incidence_has_only_constant_vertex_zero_modes a b connectedVertices
  have ranB : B.range=total.ker :=
    actual_connected_dual_face_incidence_spans_exactly_the_zero_total_face_weights c d connectedFaces
  have kerB : B.ker=A.range := by
    ext s
    exact allExact s
  have totalRan : total.range=⊤ := LinearMap.range_eq_top.mpr actual_finite_face_total_map_is_surjective
  have i := A.finrank_range_add_finrank_ker
  have j := B.finrank_range_add_finrank_ker
  have k := total.finrank_range_add_finrank_ker
  rw [kerA,Module.finrank_fintype_fun_eq_card] at i
  rw [ranB,kerB,Module.finrank_fintype_fun_eq_card] at j
  rw [totalRan,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card] at k
  omega

#print axioms the_same_closed_angular_incidence_with_connected_primal_and_dual_walks_and_exact_edge_signs_has_euler_two
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
