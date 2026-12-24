import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max

/-! All local inverses are for the same actual fixed-corotating angular
label and the same regular normal function. The elementary inequality
raw positive radius ≤ actual regular radius puts every local root into
every other relevant room's uniqueness interval after one finite
shrink. Thus their local continuous readings make one global inverse. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_same_regular_finite_meridian_on_an_entire_angular_body_has_one_positive_radius_inverse_of_its_own_actual_normal
    {C I : Type*} [TopologicalSpace C] [Nonempty C] [Fintype I]
    (X : ℝ×C→ℝ) (O : I→Set C) (oo : ∀i,IsOpen (O i)) (cover : ∀y : C,∃i,y∈O i)
    (δ : I→ℝ) (dp : ∀i,0<δ i)
    (lower : ∀ i r y,r∈Ioo (0:ℝ) (δ i) → y∈O i → r≤X (r,y))
    (v : I→ℝ×C→ℝ)
    (c : ∀i,ContinuousOn (v i) (Ioo (0:ℝ) (δ i/2)×ˢO i))
    (read : ∀i z,z∈Ioo (0:ℝ) (δ i/2)×ˢO i →
      (v i z,z.2)∈Ioo (0:ℝ) (δ i)×ˢO i ∧ X (v i z,z.2)=z.1 ∧
      ∀r∈Ioo (0:ℝ) (δ i),X (r,z.2)=z.1 → r=v i z) :
    ∃ d : ℝ,0<d ∧ (∀i,d≤δ i/2) ∧
      let W : Set (ℝ×C) := Ioo (0:ℝ) d×ˢ(univ:Set C)
      ∃ w : ℝ×C→ℝ,ContinuousOn w W ∧
        (∀z∈W,w z∈Ioo (0:ℝ) d ∧ w z≤z.1 ∧ X (w z,z.2)=z.1 ∧
          ∀r∈Ioo (0:ℝ) d,X (r,z.2)=z.1 → r=w z) ∧
        ∀i z,z∈W → z.2∈O i → w z=v i z := by
  classical
  have n : Nonempty I := ⟨(cover (Classical.choice (inferInstance : Nonempty C))).choose⟩
  let T : Finset ℝ := Finset.univ.image (fun i=>δ i/2)
  have tn : T.Nonempty := ⟨δ (Classical.choice n)/2,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  let d := T.min' tn
  have inT : d∈T := Finset.min'_mem T tn
  have d0 : 0<d := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp inT
    rw [←e]
    exact half_pos (dp i)
  have di (i : I) : d≤δ i/2 :=
    Finset.min'_le T _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨d,d0,di,?_⟩
  intro W
  have small (i : I) (r : ℝ) (hr : r∈Ioo (0:ℝ) d) : r∈Ioo (0:ℝ) (δ i) :=
    ⟨hr.1,(hr.2.trans_le (di i)).trans (half_lt_self (dp i))⟩
  have room (i : I) (z : ℝ×C) (hz : z∈W) (hi : z.2∈O i) :
      z∈Ioo (0:ℝ) (δ i/2)×ˢO i := ⟨⟨hz.1.1,hz.1.2.trans_le (di i)⟩,hi⟩
  have existsR (z : W) : ∃r : ℝ,r∈Ioo (0:ℝ) d ∧ r≤z.val.1 ∧ X (r,z.val.2)=z.val.1 := by
    obtain ⟨i,hi⟩ := cover z.val.2
    obtain ⟨h,eq,_⟩ := read i z.val (room i z.val z.property hi)
    have l : v i z.val≤z.val.1 := (lower i (v i z.val) z.val.2 h.1 h.2).trans_eq eq
    exact ⟨v i z.val,⟨h.1.1,l.trans_lt z.property.1.2⟩,l,eq⟩
  choose u ur ul ux using existsR
  let w (z : ℝ×C) : ℝ := if h : z∈W then u ⟨z,h⟩ else 0
  have exactW (z : ℝ×C) (hz : z∈W) :
      w z∈Ioo (0:ℝ) d ∧ w z≤z.1 ∧ X (w z,z.2)=z.1 := by
    unfold w
    rw [dif_pos hz]
    exact ⟨ur ⟨z,hz⟩,ul ⟨z,hz⟩,ux ⟨z,hz⟩⟩
  have eq (i : I) (z : ℝ×C) (hz : z∈W) (hi : z.2∈O i) : w z=v i z :=
    (read i z (room i z hz hi)).2.2 (w z) (small i _ (exactW z hz).1) (exactW z hz).2.2
  have wo : IsOpen W := isOpen_Ioo.prod isOpen_univ
  refine ⟨w,?_,?_,eq⟩
  · intro z hz
    obtain ⟨i,hi⟩ := cover z.2
    have hc := (c i z (room i z hz hi)).continuousAt
      ((isOpen_Ioo.prod (oo i)).mem_nhds (room i z hz hi))
    let P := W∩Prod.snd ⁻¹' O i
    have oP : IsOpen P := wo.inter ((oo i).preimage continuous_snd)
    have hP : z∈P := ⟨hz,hi⟩
    have e : w=ᶠ[𝓝 z] v i := (oP.eventually_mem hP).mono (fun y hy=>eq i y hy.1 hy.2)
    exact (hc.congr_of_eventuallyEq e).continuousWithinAt
  · intro z hz
    obtain ⟨i,hi⟩ := cover z.2
    obtain ⟨h,l,x⟩ := exactW z hz
    refine ⟨h,l,x,?_⟩
    intro r hr rx
    exact ((read i z (room i z hz hi)).2.2 r (small i r hr) rx).trans (eq i z hz hi).symm

#print axioms the_same_regular_finite_meridian_on_an_entire_angular_body_has_one_positive_radius_inverse_of_its_own_actual_normal
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
