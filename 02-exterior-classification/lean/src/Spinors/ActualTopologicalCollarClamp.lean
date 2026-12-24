import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Sets.Opens

/-! The actual product coordinate of a genuine inner or outer collar
allows its radial variable to be clamped on the very same manifold.
Closed cofinal tails ensure continuity at the physical inner boundary
of the open coordinate domain. No global compact surface or earlier
identification of the orbit space is assumed. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem actual_simply_connected_retract
    [SimplyConnectedSpace X] (i : Y→X) (r : X→Y)
    (ic : Continuous i) (rc : Continuous r) (left : LeftInverse r i) :
    SimplyConnectedSpace Y := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨left.surjective.pathConnectedSpace rc,?_⟩
  intro x y p q
  have H := SimplyConnectedSpace.paths_homotopic (p.map ic) (q.map ic)
  have J := (H.map ⟨r,rc⟩).pathCast (left x).symm (left y).symm
  have Eq (z : Path x y) : ((z.map ic).map rc).cast (left x).symm (left y).symm=z := by
    ext t
    exact left (z t)
  rw [Eq p,Eq q] at J
  exact J

structure ActualTopologicalProductCollar (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  U : TopologicalSpace.Opens X
  lower : ℝ
  coordinates : U ≃ₜ Y×(Ioi lower)
  closedTail : ∀ b>lower,IsClosed
    {x : X|∃ h : x∈(U : Set X),b≤(coordinates ⟨x,h⟩).2.val}

namespace ActualTopologicalProductCollar

def closedCore (C : ActualTopologicalProductCollar X Y) (b : ℝ) : Set X :=
  {x|∀ h : x∈(C.U : Set X),(C.coordinates ⟨x,h⟩).2.val≤b}

def collarClampCoordinates (C : ActualTopologicalProductCollar X Y) (b : ℝ)
    (hb : C.lower<b) (p : Y×Ioi C.lower) : Y×Ioi C.lower :=
  (p.1,⟨min p.2.val b,lt_min p.2.property hb⟩)

def clampToCore (C : ActualTopologicalProductCollar X Y) (b : ℝ) (hb : C.lower<b)
    (x : X) : X := by
  classical
  exact if h : x∈(C.U : Set X) then
    (C.coordinates.symm (C.collarClampCoordinates b hb (C.coordinates ⟨x,h⟩))).val
    else x

theorem clamp_formula_inside (C : ActualTopologicalProductCollar X Y) (b : ℝ) (hb : C.lower<b)
    (x : X) (h : x∈(C.U : Set X)) :
    C.clampToCore b hb x=(C.coordinates.symm (C.collarClampCoordinates b hb (C.coordinates ⟨x,h⟩))).val := by
  unfold clampToCore
  exact dite_eq_left h

theorem clamp_on_collar_image
    (C : ActualTopologicalProductCollar X Y) (b : ℝ) (hb : C.lower<b)
    {x : X} (h : x∈(C.U : Set X)) :
    C.clampToCore b hb x∈(C.U : Set X) := by
  unfold clampToCore
  rw [dite_eq_left h]
  exact (C.coordinates.symm (C.collarClampCoordinates b hb (C.coordinates ⟨x,h⟩))).property

theorem clamp_outside_collar_is_identity
    (C : ActualTopologicalProductCollar X Y) (b : ℝ) (hb : C.lower<b)
    {x : X} (h : x∉(C.U : Set X)) : C.clampToCore b hb x=x := dite_eq_right h

theorem clamp_fixes_truncation
    (C : ActualTopologicalProductCollar X Y) (b : ℝ) (hb : C.lower<b)
    {x : X} (h : x∈C.closedCore b) : C.clampToCore b hb x=x := by
  by_cases hx : x∈(C.U : Set X)
  · have E : C.collarClampCoordinates b hb (C.coordinates ⟨x,hx⟩)=C.coordinates ⟨x,hx⟩ := by
      apply Prod.ext
      · rfl
      · exact Subtype.ext (min_eq_left (h hx))
    unfold clampToCore
    rw [dite_eq_left hx,E,C.coordinates.symm_apply_apply]
  · exact C.clamp_outside_collar_is_identity b hb hx

theorem clamp_lands_in_actual_truncation
    (C : ActualTopologicalProductCollar X Y) (b : ℝ) (hb : C.lower<b) (x : X) :
    C.clampToCore b hb x∈C.closedCore b := by
  by_cases hx : x∈(C.U : Set X)
  · intro h
    let y := C.collarClampCoordinates b hb (C.coordinates ⟨x,hx⟩)
    have eq : (⟨C.clampToCore b hb x,h⟩ : C.U)=C.coordinates.symm y := by
      apply Subtype.ext
      exact dite_eq_left hx
    show (C.coordinates (⟨C.clampToCore b hb x,h⟩ : C.U)).2.val≤b
    rw [eq,C.coordinates.apply_symm_apply]
    exact min_le_right _ _
  · intro h
    rw [C.clamp_outside_collar_is_identity b hb hx] at h
    exact (hx h).elim

theorem actual_collar_clamp_continuous
    (C : ActualTopologicalProductCollar X Y) (b : ℝ) (hb : C.lower<b) :
    Continuous (C.clampToCore b hb) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x∈(C.U : Set X)
  · have q : Continuous (C.collarClampCoordinates b hb) := by
      have r : Continuous (fun p : Y×Ioi C.lower=>min p.2.val b) :=
        (continuous_subtype_val.comp continuous_snd).min continuous_const
      exact continuous_fst.prodMk (r.subtype_mk (fun p=>lt_min p.2.property hb))
    have D : Continuous (fun x : C.U=>C.clampToCore b hb x.val) := by
      have H := continuous_subtype_val.comp (C.coordinates.symm.continuous.comp (q.comp C.coordinates.continuous))
      apply H.congr
      intro z
      change (C.coordinates.symm (C.collarClampCoordinates b hb (C.coordinates z))).val=
        C.clampToCore b hb z.val
      have hz : z.val∈(C.U : Set X) := z.property
      exact (C.clamp_formula_inside b hb z.val hz).symm
    have E : ContinuousOn (C.clampToCore b hb) (C.U : Set X) :=
      continuousOn_iff_continuous_domRestrict.mpr D
    exact (E x h).continuousAt (C.U.isOpen.mem_nhds h)
  · let T := {y : X|∃ h : y∈(C.U : Set X),b≤(C.coordinates ⟨y,h⟩).2.val}
    have Tc : IsClosed T := C.closedTail b hb
    have xT : x∈Tᶜ := fun ⟨h',_⟩=>h h'
    have V : C.clampToCore b hb=ᶠ[𝓝 x] id := (Tc.isOpen_compl.eventually_mem xT).mono (fun y hy=>by
      apply C.clamp_fixes_truncation b hb
      intro h
      exact le_of_not_ge (fun e=>hy ⟨h,e⟩))
    exact continuousAt_id.congr V.symm

end ActualTopologicalProductCollar

#print axioms actual_simply_connected_retract
#print axioms ActualTopologicalProductCollar.clamp_lands_in_actual_truncation
#print axioms ActualTopologicalProductCollar.actual_collar_clamp_continuous
end
end EMClassification.Tod3.SpinObstruction
