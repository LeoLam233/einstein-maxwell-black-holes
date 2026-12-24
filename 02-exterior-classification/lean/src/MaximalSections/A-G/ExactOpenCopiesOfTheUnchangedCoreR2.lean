import C30RTod5SameAmbientClosedDoubleR3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section

/-- The unchanged original open core is literally an open part of
EACH copy in the genuine physical double. The inverse there is just
the original spatial point. Precise support exhaustion and the
transport of the actual stationary communication paths therefore
do not pass through a freshly chosen embedding. -/
theorem c30rTod5_each_actual_sign_embeds_the_whole_unchanged_open_original_core_with_its_exact_projection
    {Q : Type*} [TopologicalSpace Q]
    (K W : Set Q) (Wopen : IsOpen W) (WK : W⊆K) (x₀ : K)
    (d : Q→ℝ) (dc : Continuous d) (positive : ∀ x∈W,0<d x) (s : Bool) :
    let f : K→ℝ := fun x=>d x.val
    ∃ P : OpenPartialHomeomorph Q (ActualFillingDouble f),
      P.source=W ∧
      P.target={z | z.val.2.val∈W ∧
        (if s then 0<z.val.1 else z.val.1<0)} ∧
      (∀ x (X : x∈W),P x=actualFillingDoubleIncl f s ⟨x,WK X⟩) ∧
      (∀ z,P.symm z=z.val.2.val) ∧
      ∀ x (X : x∈W),actualFillingDoubleReflect f (P x)=
        actualFillingDoubleIncl f (!s) ⟨x,WK X⟩ := by
  classical
  intro f
  let T : Set (ActualFillingDouble f) :=
    {z | z.val.2.val∈W ∧ (if s then 0<z.val.1 else z.val.1<0)}
  let H (x : Q) : K := if Z : x∈K then ⟨x,Z⟩ else x₀
  let G : Q→ActualFillingDouble f := fun x=>actualFillingDoubleIncl f s (H x)
  let R : ActualFillingDouble f→Q := fun z=>z.val.2.val
  have Hread (x : Q) (X : x∈W) : H x=⟨x,WK X⟩ := dite_eq_left (WK X)
  have C (x : Q) (X : x∈W) : G x=actualFillingDoubleIncl f s ⟨x,WK X⟩ := by
    dsimp only [G]
    rw [Hread x X]
  have rightCopy (x : K) : R (actualFillingDoubleIncl f s x)=x.val := rfl
  have mapG (x : Q) (X : x∈W) : G x∈T := by
    rw [C x X]
    refine ⟨X,?_⟩
    change (if s then 0<(if s then f ⟨x,WK X⟩ else -f ⟨x,WK X⟩) else
      (if s then f ⟨x,WK X⟩ else -f ⟨x,WK X⟩)<0)
    have px : 0<f ⟨x,WK X⟩ := positive x X
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,neg_lt_zero] <;> exact px
  have Rg (z : ActualFillingDouble f) (Z : z∈T) : G (R z)=z := by
    have rwz : R z∈W := Z.1
    rw [C (R z) rwz]
    obtain ⟨⟨t,x⟩,eq⟩ := z.property
    have point : x=z.val.2 := congrArg Prod.snd eq
    subst x
    have cls : actualFillingDoubleIncl f t z.val.2=z := Subtype.ext eq
    have same : t=s := by
      have sign : (if s then 0<z.val.1 else z.val.1<0) := Z.2
      have e : (if t then f z.val.2 else -f z.val.2)=z.val.1 := congrArg Prod.fst eq
      have p : 0<f z.val.2 := positive (R z) Z.1
      rw [←e] at sign
      cases t <;> cases s <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true] at sign ⊢
      all_goals linarith only [p,sign]
    subst t
    exact cls
  have RC : Continuous R := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have Ro : IsOpen T := by
    change IsOpen (R ⁻¹' W ∩ {z : ActualFillingDouble f|if s then 0<z.val.1 else z.val.1<0})
    apply (Wopen.preimage RC).inter
    have ct : Continuous (fun z : ActualFillingDouble f=>z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    cases s
    · exact isOpen_Iio.preimage ct
    · exact isOpen_Ioi.preimage ct
  have GC : ContinuousOn G W := by
    have dk : Continuous f := dc.comp continuous_subtype_val
    have HC : ContinuousOn H W := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have E : Continuous (fun y : W=>(H y.val).val) :=
        continuous_subtype_val.congr (fun y=>(congrArg Subtype.val (Hread y.val y.property)).symm)
      exact E.subtype_mk _
    exact (actualFillingDouble_incl_continuous f dk s).comp_continuousOn HC
  let e : OpenPartialHomeomorph Q (ActualFillingDouble f) :=
    { toPartialEquiv :=
        { toFun := G, invFun := R, source := W, target := T, map_source' := mapG,
          map_target' := fun _ Z=>Z.1, left_inv' := fun x X=>(congrArg R (C x X)).trans (rightCopy _),
          right_inv' := Rg }
      open_source := Wopen, open_target := Ro, continuousOn_toFun := GC, continuousOn_invFun := RC.continuousOn }
  refine ⟨e,rfl,rfl,C,fun z=>rfl,?_⟩
  intro x X
  change actualFillingDoubleReflect f (G x)=_
  rw [C x X,actualFillingDouble_reflection_reads_same_incl]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_each_actual_sign_embeds_the_whole_unchanged_open_original_core_with_its_exact_projection
