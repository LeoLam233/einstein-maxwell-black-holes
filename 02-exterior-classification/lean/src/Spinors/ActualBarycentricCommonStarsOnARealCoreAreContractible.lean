import integration_tod3.SpinActualGoodNativePairsGiveConnectedPhysicalSingleAndDoubleOverlaps
import Mathlib.Analysis.Convex.Contractible

/-! Actual geometric input for a regular tetrahedral core. In the
barycentric realization of ANY finite complex a common open star is
not generally convex, but it is star-convex at the barycenter of the
original face: each ray stays inside the very simplex containing its
starting point. Thus all nonempty true single, edge, and face
intersections of the star cover are contractible. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {J:Type*} [Fintype J] [DecidableEq J]

def actualSpinClosedBarycentricSimplex (s:Finset J) : Set (J→ℝ) :=
  {x|(∀i,0≤x i) ∧ (∑i,x i)=1 ∧ ∀i,i∉s→x i=0}

def actualSpinBarycentricUnderlying (K:Set (Finset J)) : Set (J→ℝ) :=
  {x|∃s∈K,x∈actualSpinClosedBarycentricSimplex s}

def actualSpinBarycentricCommonStar (K:Set (Finset J)) (t:Finset J) : Set (J→ℝ) :=
  {x|x∈actualSpinBarycentricUnderlying K ∧ ∀i∈t,0<x i}

def actualSpinPhysicalFaceBarycenter (t:Finset J) (i:J) : ℝ:=
  if i∈t then (t.card:ℝ)⁻¹ else 0

theorem actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it
    (t:Finset J) (ht:t.Nonempty) :
    actualSpinPhysicalFaceBarycenter t∈actualSpinClosedBarycentricSimplex t ∧
      ∀i∈t,0<actualSpinPhysicalFaceBarycenter t i := by
  have c:0<(t.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr ht
  have total:(∑i,actualSpinPhysicalFaceBarycenter t i)=1:=by
    simp [actualSpinPhysicalFaceBarycenter,c.ne']
  refine ⟨⟨?_,total,?_⟩,?_⟩
  · intro i;by_cases hi:i∈t <;> simp [actualSpinPhysicalFaceBarycenter,hi,c.le]
  · intro i hn;simp [actualSpinPhysicalFaceBarycenter,hn]
  · intro i hi;simpa only [actualSpinPhysicalFaceBarycenter,ite_eq_left hi] using inv_pos.mpr c

theorem actual_spin_the_open_star_of_every_real_barycentric_face_is_contractible
    (K:Set (Finset J)) (t:Finset J) (ht:t.Nonempty) (h:(actualSpinBarycentricCommonStar K t).Nonempty) :
    let c:=actualSpinPhysicalFaceBarycenter t
    c∈actualSpinBarycentricCommonStar K t ∧ StarConvex ℝ c (actualSpinBarycentricCommonStar K t) ∧
      ContractibleSpace (actualSpinBarycentricCommonStar K t) ∧ SimplyConnectedSpace (actualSpinBarycentricCommonStar K t) := by
  intro c
  obtain ⟨hc,positive⟩:=actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it t ht
  have sub (x:J→ℝ) (s:Finset J) (hs:x∈actualSpinClosedBarycentricSimplex s) (pos:∀j∈t,0<x j) : t⊆s:=by
    intro i hi
    by_contra nn
    exact (pos i hi).ne' (hs.2.2 i nn)
  have support (s:Finset J) (st:t⊆s) : c∈actualSpinClosedBarycentricSimplex s:=
    ⟨hc.1,hc.2.1,fun i hi=>hc.2.2 i (fun w=>hi (st w))⟩
  have center:c∈actualSpinBarycentricCommonStar K t:=by
    obtain ⟨x,⟨s,sk,xs⟩,pos⟩:=h
    exact ⟨⟨s,sk,support s (sub x s xs pos)⟩,positive⟩
  have rays:StarConvex ℝ c (actualSpinBarycentricCommonStar K t):=by
    intro x hx a b ha hb ab
    obtain ⟨⟨s,sk,xs⟩,xp⟩:=hx
    have cs:=support s (sub x s xs xp)
    have active (i:J) (hi:i∈t) : 0<a*c i+b*x i:=by
      rcases ha.eq_or_lt with h0|h0
      · have b1:b=1:=by linarith
        rw [←h0,zero_mul,b1,one_mul,zero_add];exact xp i hi
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 (positive i hi)) (mul_nonneg hb (xs.1 i))
    refine ⟨⟨s,sk,fun i=>add_nonneg (mul_nonneg ha (cs.1 i)) (mul_nonneg hb (xs.1 i)),?_,?_⟩,active⟩
    · change (∑i,(a*c i+b*x i))=1
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,cs.2.1,xs.2.1,mul_one,mul_one,ab]
    · intro i hi
      change a*c i+b*x i=0
      rw [cs.2.2 i hi,xs.2.2 i hi,mul_zero,mul_zero,add_zero]
  let _ : ContractibleSpace (actualSpinBarycentricCommonStar K t):=rays.contractibleSpace h
  exact ⟨center,rays,inferInstance,inferInstance⟩

#print axioms actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it
#print axioms actual_spin_the_open_star_of_every_real_barycentric_face_is_contractible
end
end EMClassification.Tod3.SpinObstruction