import integration_tod3.SpinActualClosedBarycentricCellsReduceAllNativeLocalObstructionDataToTheirExactCombinatorialLinks

/-! In top codimension zero the only coface is the original cell.
In codimension one there are precisely its own two cofaces. On
these two kinds of link the local parity potential is immediate.
The same argument is used on the original 3-complex and on its
2-complex spherical vertex links; no dimension-specific model
or independent enumeration of same-dimensional cells appears. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

variable {J T F : Type*} [Fintype J] [DecidableEq J]

theorem actual_spin_distinct_top_cells_sharing_one_codimension_one_face_have_exactly_its_original_vertex_set_as_intersection
    (n : ℕ) (a b f : Finset J) (ha : a.card = n+1) (hb : b.card = n+1)
    (hf : f.card = n) (al : f ⊆ a) (bl : f ⊆ b) (diff : a ≠ b) : a ∩ b = f := by
  classical
  have F₀ : f ⊆ a ∩ b := fun x hx => Finset.mem_inter.mpr ⟨al hx,bl hx⟩
  have Sₐ : a ∩ b ⊆ a := fun x hx => (Finset.mem_inter.mp hx).1
  have Sᵦ : a ∩ b ⊆ b := fun x hx => (Finset.mem_inter.mp hx).2
  have H : (a ∩ b).card ≤ f.card := by
    by_contra! h
    have pa : a.card ≤ (a ∩ b).card := by omega
    have pb : b.card ≤ (a ∩ b).card := by omega
    exact diff ((Finset.eq_of_subset_of_card_le Sₐ pa).symm.trans (Finset.eq_of_subset_of_card_le Sᵦ pb))
  exact (Finset.eq_of_subset_of_card_le F₀ H).symm

theorem actual_spin_the_native_top_and_single_wall_links_supply_both_coface_paths_and_every_prescribed_local_charge
    (tet : T → Finset J) (face : F → Finset J) (lo hi : F → T)
    (n : ℕ) (s : Finset J)
    (it : Injective tet) (itf : Injective face)
    (tc : ∀ t, (tet t).card=n+1) (fc : ∀ f, (face f).card=n)
    (own : ∀ f t, face f ⊆ tet t ↔ t=lo f ∨ t=hi f)
    (live : ∀ f, lo f ≠ hi f)
    (dim : s.card = n+1 ∨ ∃ f, face f = s) :
    (∀ a b, s ⊆ tet a → s ⊆ tet b →
      Relation.ReflTransGen (actualSpinCombinatorialCofaceStep tet lo hi s) a b) ∧
    ∀ z : F → ZMod 2, ∃ q : T → ZMod 2,
      ∀ f, s ⊆ tet (lo f) → s ⊆ tet (hi f) → q (lo f) + q (hi f) = z f := by
  classical
  have link (f : F) : tet (lo f) ∩ tet (hi f) = face f :=
    actual_spin_distinct_top_cells_sharing_one_codimension_one_face_have_exactly_its_original_vertex_set_as_intersection
      n _ _ _ (tc _) (tc _) (fc _) ((own f _).mpr (Or.inl rfl)) ((own f _).mpr (Or.inr rfl))
      (fun h => live f (it h))
  have attached (f : F) (h₀ : s ⊆ tet (lo f)) (h₁ : s ⊆ tet (hi f)) : s ⊆ face f := by
    rw [←link f]
    exact fun x hx => Finset.mem_inter.mpr ⟨h₀ hx,h₁ hx⟩
  rcases dim with top | ⟨f,hf⟩
  · constructor
    · intro a b sa sb
      have aa : s=tet a := Finset.eq_of_subset_of_card_le sa (by rw [tc,top])
      have bb : s=tet b := Finset.eq_of_subset_of_card_le sb (by rw [tc,top])
      have eq : a=b := it (aa.symm.trans bb)
      subst b
      exact .refl
    · intro z
      refine ⟨fun _ => 0,?_⟩
      intro g h₀ h₁
      have H := Finset.card_le_card (attached g h₀ h₁)
      rw [top,fc] at H
      omega
  · have active (a : T) (ha : s ⊆ tet a) : a = lo f ∨ a = hi f :=
      (own f a).mp (hf.symm ▸ ha)
    have only (g : F) (h₀ : s ⊆ tet (lo g)) (h₁ : s ⊆ tet (hi g)) : g = f := by
      have e : s = face g := Finset.eq_of_subset_of_card_le (attached g h₀ h₁) (by simp only [←hf,fc,le_refl])
      exact itf (e.symm.trans hf.symm)
    constructor
    · intro a b ha hb
      rcases active a ha with rfl | rfl
      · rcases active b hb with rfl | rfl
        · exact .refl
        · exact Relation.ReflTransGen.single ⟨ha,hb,f,Or.inl ⟨rfl,rfl⟩⟩
      · rcases active b hb with rfl | rfl
        · exact Relation.ReflTransGen.single ⟨ha,hb,f,Or.inr ⟨rfl,rfl⟩⟩
        · exact .refl
    · intro z
      let q : T → ZMod 2 := fun a => if a=hi f then z f else 0
      refine ⟨q,?_⟩
      intro g h₀ h₁
      have eq := only g h₀ h₁
      subst g
      simp [q,live f]

#print axioms actual_spin_distinct_top_cells_sharing_one_codimension_one_face_have_exactly_its_original_vertex_set_as_intersection
#print axioms actual_spin_the_native_top_and_single_wall_links_supply_both_coface_paths_and_every_prescribed_local_charge
end
end EMClassification.Tod3.SpinObstruction
