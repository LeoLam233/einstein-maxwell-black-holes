import integration_tod3.SpinActualPhysicalQuaternionDefectEvaluatesToZeroOnEveryNativeTetrahedron
import integration_tod3.SpinActualObstructionCoboundaryPoly

/-! An actual closed edge link does not need an enumerated cyclic
walk. In its finite connected degree-two incidence graph, an
even-incidence chain has equal coefficients on the two edges at each
vertex, hence is constant on the whole edge link. This suffices to
integrate the genuine mod-two face charges; the needed zero sum is
the one authentic boundary row at the original geometric edge. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

variable {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def actualSpinIsOnOriginalLink (lo hi : E → V) (e : E) (v : V) : Prop :=
  lo e = v ∨ hi e = v

def actualSpinFaninBoundary (lo hi : E → V) : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) := by
  classical
  refine { toFun := fun w v => ∑ i, if actualSpinIsOnOriginalLink lo hi i v then w i else 0,
           map_add' := ?_, map_smul' := ?_ }
  · intro a b
    funext v
    change (∑ i, if actualSpinIsOnOriginalLink lo hi i v then a i+b i else 0)=
      (∑ i, if actualSpinIsOnOriginalLink lo hi i v then a i else 0)+
        (∑ i, if actualSpinIsOnOriginalLink lo hi i v then b i else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  · intro a w
    funext v
    change (∑ i, if actualSpinIsOnOriginalLink lo hi i v then a*w i else 0)=
      a*(∑ i, if actualSpinIsOnOriginalLink lo hi i v then w i else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp

theorem actual_spin_the_true_two_incident_faces_are_the_entire_closed_link_boundary_row
    (lo hi : E → V) (v : V) (a b : E) (ab : a ≠ b)
    (inc : ∀ e, actualSpinIsOnOriginalLink lo hi e v ↔ e=a ∨ e=b) (w : E → ZMod 2) :
    actualSpinFaninBoundary lo hi w v = w a+w b := by
  classical
  change (∑ i, if actualSpinIsOnOriginalLink lo hi i v then w i else 0) = _
  have H : (∑ i ∈ ({a,b} : Finset E), if actualSpinIsOnOriginalLink lo hi i v then w i else 0) =
      ∑ i, if actualSpinIsOnOriginalLink lo hi i v then w i else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ out
    have no : ¬ actualSpinIsOnOriginalLink lo hi i v := by
      intro h
      exact out (by simpa only [Finset.mem_insert,Finset.mem_singleton] using (inc i).mp h)
    exact if_neg no
  rw [← H,Finset.sum_pair ab,if_pos ((inc a).mpr (Or.inl rfl)),if_pos ((inc b).mpr (Or.inr rfl))]

theorem actual_spin_any_one_true_link_face_touches_exactly_its_two_native_fan_tetrahedra
    (lo hi : E → V) (e : E) (diff : lo e ≠ hi e) :
    actualSpinFaninBoundary lo hi (Pi.single e 1) = Pi.single (lo e) 1 + Pi.single (hi e) 1 := by
  classical
  funext v
  change (∑ i, if actualSpinIsOnOriginalLink lo hi i v then (Pi.single e (1 : ZMod 2) : E→ZMod 2) i else 0)=
    (Pi.single (lo e) (1 : ZMod 2) : V→ZMod 2) v+(Pi.single (hi e) (1 : ZMod 2) : V→ZMod 2) v
  rw [Finset.sum_eq_single e]
  · by_cases a : lo e = v
    · subst v
      simp [actualSpinIsOnOriginalLink,Pi.single_apply,diff,diff.symm]
    · by_cases b : hi e = v
      · subst v
        simp [actualSpinIsOnOriginalLink,Pi.single_apply,a,Ne.symm a]
      · simp [actualSpinIsOnOriginalLink,Pi.single_apply,a,b,Ne.symm a,Ne.symm b]
  · intro i _ ie
    simp [Pi.single_apply,ie,Ne.symm ie]
  · intro h
    exact (h (Finset.mem_univ e)).elim

theorem actual_spin_the_original_connected_two_incidence_link_integrates_every_true_zero_sum_face_charge_without_selecting_a_cycle_enumeration
    (lo hi : E → V) (base : V)
    (diff : ∀ e, lo e ≠ hi e)
    (inc : ∀ v, ∃ a b : E, a ≠ b ∧
      ∀ e, actualSpinIsOnOriginalLink lo hi e v ↔ e=a ∨ e=b)
    (connected : ∀ v w,
      Relation.ReflTransGen (fun v w => ∃ e, (lo e=v ∧ hi e=w) ∨ (hi e=v ∧ lo e=w)) v w)
    (z : E → ZMod 2) (round : ∑ e, z e = 0) :
    ∃ q : V → ZMod 2, ∀ e, q (lo e)+q (hi e)=z e := by
  classical
  let d := actualSpinFaninBoundary lo hi
  let φ := actualSpinFaceChargeLinear z
  have kills : LinearMap.ker d ≤ LinearMap.ker φ := by
    intro w hw
    have h := LinearMap.mem_ker.mp hw
    choose a b distinct two using inc
    have equal (v : V) : w (a v)=w (b v) := by
      have sum := actual_spin_the_true_two_incident_faces_are_the_entire_closed_link_boundary_row
        lo hi v (a v) (b v) (distinct v) (two v) w
      change d w v = _ at sum
      rw [h] at sum
      calc
        w (a v) = w (a v)+(w (b v)+w (b v)) := by
          rw [ActualDualWalk.zmod_two_add_self,add_zero]
        _ = (w (a v)+w (b v))+w (b v) := (add_assoc _ _ _).symm
        _ = w (b v) := by rw [show w (a v)+w (b v) = 0 from sum.symm,zero_add]
    have touch (v : V) (e : E) (ev : actualSpinIsOnOriginalLink lo hi e v) : w e = w (a v) := by
      rcases (two v e).mp ev with ae | be
      · rw [ae]
      · rw [be,equal]
    have walk (v w₀ : V)
        (r : Relation.ReflTransGen (fun v w => ∃ e, (lo e=v ∧ hi e=w) ∨ (hi e=v ∧ lo e=w)) v w₀) :
        w (a v)=w (a w₀) := by
      induction r with
      | refl => rfl
      | tail h₁ h₂ ih =>
        obtain ⟨e,he|he⟩ := h₂
        · exact ih.trans ((touch _ e (Or.inl he.1)).symm.trans (touch _ e (Or.inr he.2)))
        · exact ih.trans ((touch _ e (Or.inr he.1)).symm.trans (touch _ e (Or.inl he.2)))
    have const (e : E) : w e = w (a base) :=
      (touch (lo e) e (Or.inl rfl)).trans (walk base (lo e) (connected base (lo e))).symm
    apply LinearMap.mem_ker.mpr
    change (∑ e,w e*z e)=0
    simp only [const,← Finset.mul_sum,round,mul_zero]
  obtain ⟨β,hβ⟩ := SpinObstructionPoly.linear_functional_coboundary_of_kills_cycles d φ kills
  refine ⟨fun v => β (Pi.single v 1),?_⟩
  intro e
  have r : β (d (Pi.single e 1)) = z e :=
    (congrArg (fun f : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 => f (Pi.single e 1)) hβ).trans
      (actual_spin_real_face_charge_on_one_oriented_triangle z e)
  rw [show d (Pi.single e 1) = Pi.single (lo e) 1 + Pi.single (hi e) 1 from
    actual_spin_any_one_true_link_face_touches_exactly_its_two_native_fan_tetrahedra lo hi e (diff e),map_add] at r
  exact r

#print axioms actual_spin_the_true_two_incident_faces_are_the_entire_closed_link_boundary_row
#print axioms actual_spin_any_one_true_link_face_touches_exactly_its_two_native_fan_tetrahedra
#print axioms actual_spin_the_original_connected_two_incidence_link_integrates_every_true_zero_sum_face_charge_without_selecting_a_cycle_enumeration
end
end EMClassification.Tod3.SpinObstruction