import integration_tod3.SpinActualPhysicalDualStarDoubleCoverFromFiniteIncidentTetrahedra
import integration_tod3.SpinActualObstructionCoboundaryPoly

/-! The cellular dual-charge argument needs only connected closed
cells, not overlapping chart stars based at their distant centers.
On each closed cell the globally trivialized charge gives a genuinely
locally constant label, hence a single label even at its faces. This
version can be used twice on a closed triangulated three-manifold:
first on its spherical links, then on the entire manifold. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {B Tet F : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B]
  [SimplyConnectedSpace B] [Fintype Tet]

theorem actual_spin_compatible_local_side_labels_on_real_closed_connected_cells_descend_to_one_label_per_cell
    (base : B) (K : Tet → Set B) (closed : ∀ t, IsClosed (K t))
    (cover : ∀ x, ∃ t, x ∈ K t) (connected : ∀ t, IsPreconnected (K t))
    (lo hi : F → Tet)
    (incident : ∀ x a b, x ∈ K a → x ∈ K b →
      Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b)
    (p : Tet → B) (pm : ∀ t, p t ∈ K t)
    (face : F → B) (fm : ∀ f, face f ∈ K (lo f) ∩ K (hi f))
    (U : B → Set B) (op : ∀ i, IsOpen (U i)) (inside : ∀ i, i ∈ U i)
    (z : F → ZMod 2) (Q : B → Tet → ZMod 2)
    (flip : ∀ i f x, x ∈ U i → x ∈ K (lo f) → x ∈ K (hi f) →
      Q i (lo f) + Q i (hi f) = z f) :
    ∃ q : Tet → ZMod 2, ∀ f, q (lo f) + q (hi f) = z f := by
  obtain ⟨A,AU,read⟩ :=
    actual_spin_closed_physical_cells_build_true_intersection_sign_cover K closed cover lo hi
      incident U op inside z Q flip
  obtain ⟨a,aloc,glue⟩ := A.actual_global_trivialization base
  let b (t : Tet) (x : K t) : ZMod 2 := a x.val x.val + Q x.val t
  have locally (t : Tet) : IsLocallyConstant (b t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let i : B := x.val
    have L : (fun y : K t => a i y.val) =ᶠ[𝓝 x] (fun _ => a i i) :=
      (aloc i i (A.mem_U i)).comp_tendsto continuous_subtype_val.continuousAt
    have W : ∀ᶠ y : K t in 𝓝 x, y.val ∈ U i :=
      continuous_subtype_val.continuousAt.eventually ((op i).mem_nhds (inside i))
    filter_upwards [L,W] with y hL hU
    have inNative : y.val ∈ U i ∩ U y.val := ⟨hU,inside y.val⟩
    have G := glue i y.val y.val (by rw [AU i,AU y.val]; exact inNative)
    rw [read i y.val y.val inNative t y.property] at G
    change a y.val y.val + Q y.val t = a i i + Q i t
    change a i y.val = a i i at hL
    rw [G,hL,add_assoc,add_assoc,ActualDualWalk.zmod_two_add_self,add_zero]
  have const (t : Tet) (x y : K t) : b t x = b t y := by
    let _ : PreconnectedSpace (K t) := isPreconnected_iff_preconnectedSpace.mp (connected t)
    exact (locally t).apply_eq_of_preconnectedSpace x y
  refine ⟨fun t => b t ⟨p t,pm t⟩,?_⟩
  intro f
  let x := face f
  have I₀ : x ∈ K (lo f) := (fm f).1
  have I₁ : x ∈ K (hi f) := (fm f).2
  change b (lo f) ⟨p (lo f),pm (lo f)⟩ + b (hi f) ⟨p (hi f),pm (hi f)⟩ = z f
  rw [const (lo f) ⟨p (lo f),pm (lo f)⟩ ⟨x,I₀⟩,
    const (hi f) ⟨p (hi f),pm (hi f)⟩ ⟨x,I₁⟩]
  change (a x x + Q x (lo f)) + (a x x + Q x (hi f)) = z f
  calc
    _ = (a x x + a x x) + (Q x (lo f) + Q x (hi f)) := by abel
    _ = z f := by rw [ActualDualWalk.zmod_two_add_self,zero_add,flip x f x (inside x) I₀ I₁]

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem actual_spin_the_closed_original_triangulated_three_body_has_no_mod_two_two_cycle_obstruction_after_its_own_local_link_checks
    (base : B) (K : Tet → Set B) (closed : ∀ t, IsClosed (K t))
    (cover : ∀ x, ∃ t, x ∈ K t) (connected : ∀ t, IsPreconnected (K t))
    (lo hi : F → Tet)
    (incident : ∀ x a b, x ∈ K a → x ∈ K b →
      Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b)
    (p : Tet → B) (pm : ∀ t, p t ∈ K t)
    (face : F → B) (fm : ∀ f, face f ∈ K (lo f) ∩ K (hi f))
    (U : B → Set B) (op : ∀ i, IsOpen (U i)) (inside : ∀ i, i ∈ U i)
    (d₃ : (Tet → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2))
    (d₂ : (F → ZMod 2) →ₗ[ZMod 2] V)
    (dd : ∀ t, d₂ (d₃ t) = 0) (row : ∀ t f, d₃ t f = t (lo f) + t (hi f))
    (localLink : ∀ z, d₂ z = 0 → ∀ i, ∃ q : Tet → ZMod 2,
      ∀ f x, x ∈ U i → x ∈ K (lo f) → x ∈ K (hi f) → q (lo f) + q (hi f) = z f) :
    LinearMap.ker d₂ = LinearMap.range d₃ ∧
      ∀ φ : (F → ZMod 2) →ₗ[ZMod 2] ZMod 2, (∀ t, φ (d₃ t) = 0) →
        ∃ β : V →ₗ[ZMod 2] ZMod 2, β.comp d₂ = φ := by
  have gen : LinearMap.ker d₂ = LinearMap.range d₃ := by
    apply le_antisymm
    · intro z hz
      choose Q Qok using localLink z (LinearMap.mem_ker.mp hz)
      obtain ⟨t,write⟩ :=
        actual_spin_compatible_local_side_labels_on_real_closed_connected_cells_descend_to_one_label_per_cell
          base K closed cover connected lo hi incident p pm face fm U op inside z Q Qok
      exact ⟨t,funext (fun f => (row t f).trans (write f))⟩
    · rintro _ ⟨t,rfl⟩
      exact LinearMap.mem_ker.mpr (dd t)
  refine ⟨gen,fun φ vanish => SpinObstructionPoly.linear_functional_coboundary_of_kills_cycles d₂ φ ?_⟩
  rw [gen]
  rintro _ ⟨t,rfl⟩
  exact LinearMap.mem_ker.mpr (vanish t)

#print axioms actual_spin_compatible_local_side_labels_on_real_closed_connected_cells_descend_to_one_label_per_cell
#print axioms actual_spin_the_closed_original_triangulated_three_body_has_no_mod_two_two_cycle_obstruction_after_its_own_local_link_checks
end
end EMClassification.Tod3.SpinObstruction