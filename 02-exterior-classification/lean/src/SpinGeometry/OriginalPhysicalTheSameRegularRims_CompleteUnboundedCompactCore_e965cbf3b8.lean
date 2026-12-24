import C30RSeatSpin.OriginalPhysicalTheSameRegularLogCollarDirectlyWritesItsOwnPositiveHalfProductForTheActualFaceAttachment
import C30RSeatSpin.OriginalPhysicalTheSameOrbitEndCutsFillOnlyTheTrueCompactFacesAndKeepAllOriginalUnboundedCollarsR3

/-! Fill exactly the genuine finite normal ends. The finite charts are
written at their regular radius and their own angular labels. The closed
faces and every compact positive cutoff are obtained in the same attached
space; the harmonic end and all genuine cylinders stay unbounded. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology SpinEnd
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {Q I J Ω:Type*} {Y:I⊕J→Type*}
  [TopologicalSpace Q] [T2Space Q] [Fintype I] [Fintype J]
  [∀l,TopologicalSpace (Y l)] [∀j:J,T2Space (Y (.inr j))]
  [∀j:J,CompactSpace (Y (.inr j))] [TopologicalSpace Ω] [CompactSpace Ω]

theorem the_actual_regular_logarithmic_roster_constructs_its_own_filled_positive_half_and_all_late_compact_cuts_without_filling_any_unbounded_end
    (W : ∀l,ActualTopologicalProductCollar Q (Y l))
    (sep : Pairwise fun i j=>Disjoint ((W i).U:Set Q) ((W j).U:Set Q))
    (angular : ∀j:J,Y (.inr j)≃ₜΩ)
    (compact : ∀d:I⊕J→ℝ,(∀l,(W l).lower<d l)→
      IsCompact (originalDistinctAngularEndCut W d (Finset.univ:Finset (I⊕J)))) :
    let U:=fun j:J=>(W (.inr j)).U
    let L:=fun j:J=>Real.exp (-(W (.inr j)).lower)
    let a:=fun j:J=>L j/4
    let cut := fun j:J=>actualSpinFiniteRegularHalfProductOfItsOwnLogarithmicCollar (W (.inr j))
    let D := theSameActualRegularFiniteFaceAttachment U L cut
      (fun i j ne=>sep (show (Sum.inr i:I⊕J)≠Sum.inr j from fun h=>ne (Sum.inr.inj h)))
    let V := fun j=>range (D.collar j)
    let room (j:J) : V j≃ₜ Y (.inr j)×Ico (0:ℝ) (L j) :=
      (D.collar_openEmbedding j).isEmbedding.toHomeomorph.symm
    let outer (j:J) : V j≃ₜ Ω×Ico (0:ℝ) (L j) :=
      (room j).trans ((angular j).prodCongr (Homeomorph.refl _))
    let b:=actualSpinOriginalFiniteCompactBoundaryHeight V L a outer
    ∃ (bc:Continuous b) (bn:∀x,0≤b x) (e:(b ⁻¹' Ioi (0:ℝ):Set D.Space)≃ₜQ)
      (away:∀i:I,∀q∈((W (.inl i)).U:Set Q),(1:ℝ)≤b (e.symm q).val),
      (∀q,(e.symm q).val=D.old q) ∧ IsCompact {x|b x=0} ∧
      let A:=fun i:I=>actualSpinOldOrbitCollarOnTheSameFilledOpenHalf bc e (W (.inl i)) 1 zero_lt_one (away i)
      Pairwise (fun i j=>Disjoint ((A i).U:Set D.Space) ((A j).U:Set D.Space)) ∧
      ∀d:I⊕J→ℝ,(∀l,(W l).lower<d l)→
        IsCompact (originalDistinctAngularEndCut A (fun i=>d (.inl i)) (Finset.univ:Finset I)) := by
  classical
  intro U L a cut D V room outer b
  have Lp (j:J):0<L j:=Real.exp_pos _
  have ap (j:J):0<a j:=div_pos (Lp j) (by norm_num)
  have small (j:J):2*a j<L j:=by dsimp only [a]; linarith only [Lp j]
  have se : Pairwise fun i j=>Disjoint (U i:Set Q) (U j:Set Q) :=
    fun i j ne=>sep (show (Sum.inr i:I⊕J)≠Sum.inr j from fun h=>ne (Sum.inr.inj h))
  have closed (j : J) : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      IsClosed {q : Q | ∃ h : q ∈ U j, ((cut j) ⟨q,h⟩).2.val ≤ t} :=
    ⟨L j,Lp j,(the_same_regular_logarithmic_collar_supplies_the_exact_positive_half_product_and_its_closed_physical_levels
      (W (.inr j))).2⟩
  letI : T2Space D.Space :=
    the_same_physical_closed_regular_cuts_make_the_attachment_of_all_actual_finite_angular_faces_hausdorff
      U L Lp cut se closed
  obtain ⟨bc,bn,compactSeam,seam,_scale,E,project⟩ :=
    the_same_actual_finite_gravity_angular_attachment_supplies_the_single_original_boundary_height_and_an_exact_positive_half_orbit_reader
      U L a Lp ap small cut se angular closed
  let e := (actualFinitePositiveGraphOfItsOriginalHeight b bc bn).trans E
  have old (q:Q) : (e.symm q).val=D.old q:=project q
  have off (i:I) (q:Q) (hq:q∈(W (.inl i)).U) (j:J) : (e.symm q).val∉V j:=by
    rintro ⟨z,ez⟩
    have x : D.collar j z=D.old q:=ez.trans (old q)
    obtain ⟨y,qt,_⟩:=(D.collar_eq_old j z q).mp x
    have hit : q∈(W (.inr j)).U:=qt ▸ y.property
    exact Set.disjoint_left.mp (sep (show (Sum.inl i:I⊕J)≠Sum.inr j from by intro h; cases h)) hq hit
  have away (i:I) (q:Q) (hq:q∈(W (.inl i)).U) : (1:ℝ)≤b (e.symm q).val := by
    have none (j:J) : 1-actualSpinOneOriginalCompactBoundaryHeight (V j) (L j) (a j) (outer j) (e.symm q).val=0:=by
      rw [((actual_spin_a_genuine_original_compact_boundary_collar_pays_its_nonnegative_global_height_and_its_exact_small_normal_clock
        (V j) (D.collar_openEmbedding j).isOpen_range (L j) (a j) (ap j) (small j) (outer j)).2.2.2.2
          (e.symm q).val (off i q hq j)),sub_self]
    change (1:ℝ)≤1-Finset.univ.sum (fun j:J=>1-actualSpinOneOriginalCompactBoundaryHeight
      (V j) (L j) (a j) (outer j) (e.symm q).val)
    rw [Finset.sum_eq_zero (fun j _=>none j),sub_zero]
  refine ⟨bc,bn,e,away,old,compactSeam,?_⟩
  intro A
  have finish (d:I⊕J→ℝ) (late:∀l,(W l).lower<d l) :
        Pairwise (fun i j=>Disjoint ((A i).U:Set D.Space) ((A j).U:Set D.Space)) ∧
        IsCompact (originalDistinctAngularEndCut A (fun i=>d (.inl i)) (Finset.univ:Finset I)) := by
    let r (j:J) := Real.exp (-d (.inr j))
    have rl (j:J):r j<L j:=Real.exp_lt_exp.mpr (neg_lt_neg (late (.inr j)))
    let lift (j:J) (z:Y (.inr j)×Icc (0:ℝ) (r j)) : OriginalRegularFiniteWindow (Y (.inr j)) (L j) :=
      (z.1,⟨z.2.val,z.2.property.1,z.2.property.2.trans_lt (rl j)⟩)
    let cap (j:J) : C(Y (.inr j)×Icc (0:ℝ) (r j),D.Space) := {
      toFun := fun z=>D.collar j (lift j z)
      continuous_toFun := (D.collar_openEmbedding j).continuous.comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)) }
    have edge : ∀x,b x=0→∃j:J,∃ y:Y (.inr j),cap j (y,⟨0,le_rfl,(Real.exp_pos _).le⟩)=x := by
      intro x hx
      have outside := (seam x).mp hx
      rcases D.whole_actual_carrier_is_covered x with old|⟨j,z,hz⟩
      · exact (outside old).elim
      · have hz₀ : z∈D.face j := by
          by_contra nz
          let p : ↥((D.face j)ᶜ : Set (OriginalRegularFiniteWindow (Y (.inr j)) (L j))) := ⟨z,nz⟩
          exact outside ⟨((D.positive j).symm p).val,(D.collar_on_positive j p).symm.trans hz⟩
        refine ⟨j,z.1,?_⟩
        change D.collar j (lift j (z.1,⟨0,le_rfl,(Real.exp_pos _).le⟩))=x
        have p : lift j (z.1,⟨0,le_rfl,(Real.exp_pos _).le⟩)=z :=
          Prod.ext rfl (Subtype.ext (show (0:ℝ)=z.2.val from (show z.2.val=(0:ℝ) from hz₀).symm))
        rw [p]
        exact hz
    have read (j:J) (q:Q) (hq:q∈(W (.inr j)).U) :
        let y:=(W (.inr j)).coordinates ⟨q,hq⟩
        ∀h:d (.inr j)<y.2.val,
          cap j (y.1,⟨Real.exp (-y.2.val),(Real.exp_pos _).le,
            Real.exp_le_exp.mpr (neg_le_neg h.le)⟩)=(e.symm q).val := by
      intro y h
      rw [old q]
      let v : ↥((D.face j)ᶜ : Set (OriginalRegularFiniteWindow (Y (.inr j)) (L j))) :=
        (D.positive j) ⟨q,hq⟩
      change D.collar j (lift j _) = D.old q
      have samePoint : lift j (y.1,⟨Real.exp (-y.2.val),(Real.exp_pos _).le,
          Real.exp_le_exp.mpr (neg_le_neg h.le)⟩)=v.val := rfl
      rw [samePoint,D.collar_on_positive]
      exact congrArg D.old (congrArg Subtype.val ((D.positive j).symm_apply_apply ⟨q,hq⟩))
    exact (actual_spin_the_original_cut_with_its_own_finite_physical_caps_gives_the_same_filled_half_and_its_true_compact_remaining_cut
      bc bn e W d sep (compact d late) (fun _=>1) (fun _=>zero_lt_one) away cap edge read).2
  let canonical (l : I⊕J) := (W l).lower+1
  refine ⟨(finish canonical (fun l=>lt_add_one _)).1,fun d late=>(finish d late).2⟩

#print axioms the_actual_regular_logarithmic_roster_constructs_its_own_filled_positive_half_and_all_late_compact_cuts_without_filling_any_unbounded_end
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
