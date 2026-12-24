import TOD2_REALIZATION_ACTUAL_CAUSAL_AFFINE_CUT_OWN_ROOM_R2
import TOD2_REALIZATION_ACTUAL_CLOCK_FIRST_ROOT_CONTACT_R2

/-! Once the actual causal horizon excludes return, all ambient
causal words between genuine exterior points are confined. A
piece cannot leave and return unnoticed between two junctions:
its exact affine tail from a putative outside point is a causal
piece of the same actual spacetime. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actual_causal_piece_is_confined_if_physical_outside_cannot_return
    (g:MetricField M) (v:(x:M)→TVec x) (D:Set M)
    (NR:∀p q:M,CausalPiece g v p q→q∈D→p∈D)
    (p q:D) (P:CausalPiece g v p.val q.val) :
    CausalPieceIn g v D p q := by
  obtain ⟨γ,γ0,γ1,C,F⟩:=P
  refine ⟨γ,γ0,γ1,?_,C,F⟩
  intro t T
  by_cases t1:t=1
  · rw [t1,γ1]
    exact q.property
  have Z:t<1:=lt_of_le_of_ne T.2 t1
  have X : MapsTo γ (Icc t 1) (univ:Set M):=fun _ _=>mem_univ _
  obtain ⟨c,c0,c1,_,Cc,Dc⟩:=causal_piece_actual_affine_cut_confined_to_its_own_image
    g v univ γ T.1 Z le_rfl X C F
  have N : CausalPiece g v (γ t) (γ 1):=⟨c,c0,c1,Cc,Dc⟩
  exact NR (γ t) (γ 1) N (γ1.symm ▸ q.property)

theorem actual_ambient_causal_word_is_confined_if_physical_outside_cannot_return
    (g:MetricField M) (v:(x:M)→TVec x) (D:Set M)
    (NR:∀p q:M,CausalPiece g v p q→q∈D→p∈D)
    (p q:D) (P:CausalReach g v p.val q.val) :
    CausalIn g v D p q := by
  have go (b:M) (J:CausalReach g v p.val b) : ∀Hb:b∈D,CausalIn g v D p ⟨b,Hb⟩ := by
    induction J with
    | refl =>
      intro H
      exact Relation.ReflTransGen.refl
    | @tail a b _ line ih =>
      intro H
      have u:a∈D:=NR a b line H
      exact (ih u).tail (actual_causal_piece_is_confined_if_physical_outside_cannot_return
        g v D NR ⟨a,u⟩ ⟨b,H⟩ line)
  exact go q.val P q.property

theorem original_ingoing_attachment_causal_pieces_cannot_send_from_added_region
    {X I:Type*} {C:I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (C i)]
    (e:∀i,OpenPartialHomeomorph (C i) X)
    [ChartedSpace SpaceTimeModel (Space e)]
    (G:MetricField (Space e)) (V:(x:Space e)→TVec x)
    (f:X→ℝ) (r:∀i,C i→ℝ) (F:∀x,0<f x) (Fc:Continuous f) (Rc:∀i,Continuous (r i))
    (agrees:∀i x,x∈(e i).source→f (e i x)=r i x)
    (only_source:∀i x,0<r i x→x∈(e i).source)
    (loc:∀ (γ:ℝ→Space e) (i:I) (a b:ℝ),a∈Icc (0:ℝ) 1→b∈Icc (0:ℝ) 1→a≤b→
      ContinuousOn γ (Icc (0:ℝ) 1)→
      (∀s∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel γ s∧
        FutureCausal G V (γ s) (velocity γ s))→
      (∀s∈Icc a b,γ s∈range (collarIncl e i))→
      gluedOriginalScalar e f r (γ a)=0→gluedOriginalScalar e f r (γ b)≤0) :
    ∀x y,CausalPiece G V x y→y∈range (exteriorIncl e)→x∈range (exteriorIncl e) := by
  have positive := glued_original_positive_scalar_exactly_exterior e f r F only_source
  intro x y P Yin
  rw [←positive] at Yin ⊢
  by_contra! Xout
  obtain ⟨γ,γ0,γ1,Cγ,T⟩:=P
  have out : gluedOriginalScalar e f r x≤0 := not_lt.mp Xout
  rw [←γ0] at out
  have H := original_glued_radius_preserves_nonpositive_side e f r F Fc Rc agrees γ 0 1 zero_le_one Cγ out
    (fun i a b A B ab room zero=>loc γ i a b A B ab Cγ T room zero)
  rw [γ1] at H
  exact (not_lt_of_ge H) Yin

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_causal_piece_is_confined_if_physical_outside_cannot_return
#print axioms EMClassification.ConverseGlue.actual_ambient_causal_word_is_confined_if_physical_outside_cannot_return
#print axioms EMClassification.ConverseGlue.original_ingoing_attachment_causal_pieces_cannot_send_from_added_region
