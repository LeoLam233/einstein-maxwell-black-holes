import integration_tod3.SpinActualTheOriginalAndItsOppositeOrbitLiftAreLiterallySpinStructuresOnTheTwoRestrictedMetricHalvesR2

/-!
The genuine copy chart on the ambient double does not assert equality
of arbitrary totalized inverse chart functions outside their physical
room. On the two actual open subtypes, the literal old inverse lands
in its correct half and the two inclusion maps cancel. This produces
the reversed spin lift on the exact negative restriction, with the
same old quaternion transitions and no structure on copied matter.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Function Tod4 SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

def actualSpinTheTrueCopiedHalfHomeomorph (U : Set M) (ρ : M≃ₜ M) :
    ((ρ : M→M) ⁻¹' U : Set M) ≃ₜ U := by
  let V : Set M := (ρ : M→M) ⁻¹' U
  let f : V→U := fun x=>⟨ρ x.val,x.property⟩
  let b : U→V := fun x=>⟨ρ.symm x.val,by
    change ρ (ρ.symm x.val)∈U
    rw [ρ.apply_symm_apply]
    exact x.property⟩
  have left : LeftInverse b f := by
    intro x
    exact Subtype.ext (ρ.symm_apply_apply x.val)
  have right : RightInverse b f := by
    intro x
    exact Subtype.ext (ρ.apply_symm_apply x.val)
  exact
    { toFun := f
      invFun := b
      left_inv := left
      right_inv := right
      continuous_toFun := (ρ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (ρ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

private theorem actualSpin_RiemannianAtlas_ext_charts_and_Gram
    {M : Type*} [TopologicalSpace M] (A B : ActualSpatialMetricAtlas M)
    (c : A.chart=B.chart) (h : A.metric=B.metric) : A=B := by
  cases A
  cases B
  cases c
  cases h
  rfl

theorem actual_spin_the_two_literal_physical_half_atlases_are_related_by_the_original_reflection_in_every_genuine_chart_and_its_untruncated_inverse
    {U : Set M} (Uo : IsOpen U) [Nonempty U] (A : ActualSpatialMetricAtlas M)
    (ρ : M≃ₜ M) (inv : ∀ x,ρ (ρ x)=x)
    (copy : ∀ p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (A.chart p.val))
    (gram : ∀ p : U,A.metric (ρ p.val)=A.metric p.val)
    (back : ∀ p : U,∀ y,(A.chart p.val).symm y∈U) :
    let V := ρ ⁻¹' U
    let Vo := Uo.preimage ρ.continuous
    let J := actualSpinTheTrueCopiedHalfHomeomorph U ρ
    letI : Nonempty V := ⟨J.symm (Classical.choice inferInstance)⟩
    A.restrictOpen V Vo=(A.restrictOpen U Uo).homeomorphCopiedAtlas J := by
  intro V Vo J
  let _ : Nonempty V := ⟨J.symm (Classical.choice (inferInstance : Nonempty U))⟩
  let B := A.restrictOpen U Uo
  let C := A.restrictOpen V Vo
  let IU := ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
  let IV := ActualSpatialMetricAtlas.restrictOpenInclusion V Vo
  have su (p : U) : p∈IU.source := by
    change p∈(Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U→M)).source
    rw [Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source]
    exact mem_univ _
  have sv (p : V) : p∈IV.source := by
    change p∈(Vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V→M)).source
    rw [Vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source]
    exact mem_univ _
  have cj (p : V) : A.chart p.val=ρ.toOpenPartialHomeomorph.trans (A.chart (J p).val) := by
    have eq : ρ (J p).val=p.val := inv p.val
    have H := copy (J p)
    rwa [eq] at H
  apply actualSpin_RiemannianAtlas_ext_charts_and_Gram
  · funext p
    change C.chart p=B.homeomorphCopiedChart J p
    refine OpenPartialHomeomorph.ext _ _ ?_ ?_ ?_
    · intro q
      rw [B.homeomorphCopiedChart_point]
      change A.restrictOpenChart V Vo p q=A.restrictOpenChart U Uo (J p) (J q)
      rw [A.restrictOpenChart_apply,A.restrictOpenChart_apply]
      exact congrArg (fun W : OpenPartialHomeomorph M SpaceModel=>W q.val) (cj p)
    · intro y
      let z : U := ⟨(A.chart (J p).val).symm y,back (J p) y⟩
      have iu : IU.symm ((A.chart (J p).val).symm y)=z := by
        have e : IU z=(A.chart (J p).val).symm y :=
          ActualSpatialMetricAtlas.restrictOpenInclusion_apply U Uo z
        rw [←e]
        exact IU.left_inv (su z)
      have iv : IV.symm (ρ.symm ((A.chart (J p).val).symm y))=J.symm z := by
        have e : IV (J.symm z)=ρ.symm ((A.chart (J p).val).symm y) :=
          ActualSpatialMetricAtlas.restrictOpenInclusion_apply V Vo (J.symm z)
        rw [←e]
        exact IV.left_inv (sv (J.symm z))
      change (A.restrictOpenChart V Vo p).symm y=J.symm ((A.restrictOpenChart U Uo (J p)).symm y)
      change IV.symm ((A.chart p.val).symm y)=J.symm (IU.symm ((A.chart (J p).val).symm y))
      rw [cj p,iu]
      exact iv
    · rw [B.homeomorphCopiedChart_source]
      change (A.restrictOpenChart V Vo p).source=J ⁻¹' (A.restrictOpenChart U Uo (J p)).source
      rw [A.restrictOpenChart_source,A.restrictOpenChart_source,cj p,OpenPartialHomeomorph.trans_source]
      ext q
      change (q.val∈ρ.toOpenPartialHomeomorph.source ∧ ρ q.val∈(A.chart (J p).val).source)↔
        ρ q.val∈(A.chart (J p).val).source
      simp
  · funext p
    have eq : ρ (J p).val=p.val := inv p.val
    change A.metric p.val=A.metric (J p).val
    exact eq ▸ gram (J p)

theorem actual_spin_the_same_native_positive_lift_automatically_constructs_its_oppositely_oriented_lift_on_the_genuine_negative_half
    {U : Set M} (Uo : IsOpen U) [Nonempty U] (A : ActualSpatialMetricAtlas M)
    (ρ : M≃ₜ M) (inv : ∀ x,ρ (ρ x)=x)
    (copy : ∀ p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (A.chart p.val))
    (gram : ∀ p : U,A.metric (ρ p.val)=A.metric p.val)
    (back : ∀ p : U,∀ y,(A.chart p.val).symm y∈U)
    (F : ActualC30RMarkedSpinLift (A.restrictOpen U Uo)) :
    let V := ρ ⁻¹' U
    let Vo := Uo.preimage ρ.continuous
    let J := actualSpinTheTrueCopiedHalfHomeomorph U ρ
    letI : Nonempty V := ⟨J.symm (Classical.choice inferInstance)⟩
    ∃ K : ActualC30RMarkedSpinLift (A.restrictOpen V Vo),
      (∀ p y,K.coframe p y= -F.coframe (J p) y) ∧
      ∀ p q x,K.lift p q x=F.lift (J p) (J q) (J x) := by
  intro V Vo J
  let _ : Nonempty V := ⟨J.symm (Classical.choice (inferInstance : Nonempty U))⟩
  have eq := actual_spin_the_two_literal_physical_half_atlases_are_related_by_the_original_reflection_in_every_genuine_chart_and_its_untruncated_inverse
    Uo A ρ inv copy gram back
  let L := F.negativeCoframeCopy.homeomorphCopiedSpinLift J
  have rows := F.actual_the_literally_copied_opposite_frame_retains_the_original_metric_and_every_native_quaternion J
  obtain ⟨Lframe,_,Llift⟩ := rows
  let K : ActualC30RMarkedSpinLift (A.restrictOpen V Vo) := eq.symm ▸ L
  have E : K.coframe=L.coframe ∧ K.lift=L.lift := by
    have transport {P Q : ActualSpatialMetricAtlas V}
        (p : P=Q) (L : ActualC30RMarkedSpinLift Q) :
        let H : ActualC30RMarkedSpinLift P := p.symm ▸ L
        H.coframe=L.coframe ∧ H.lift=L.lift := by
      cases p
      exact ⟨rfl,rfl⟩
    exact transport eq L
  exact ⟨K,fun p y=>(congrFun (congrFun E.1 p) y).trans (Lframe p y),
    fun p q x=>(congrFun (congrFun (congrFun E.2 p) q) x).trans (Llift p q x)⟩

theorem actual_spin_the_genuine_original_and_copied_half_charts_automatically_register_both_physical_spin_lifts_with_one_original_set_of_quaternions
    {U : Set M} (Uo : IsOpen U) [Nonempty U] (A : ActualSpatialMetricAtlas M)
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N) (F : ActualC30RMarkedSpinLift C)
    (ρ : M≃ₜ M) (inv : ∀ x,ρ (ρ x)=x)
    (chart : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (metric : ∀ p : U,A.metric p.val=C.metric (e p))
    (chartCopy : ∀ p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
      (actualSpinOriginalChartInThePositiveHalf U Uo e C p))
    (metricCopy : ∀ p : U,A.metric (ρ p.val)=C.metric (e p)) :
    let V := ρ ⁻¹' U
    let Vo := Uo.preimage ρ.continuous
    let J := actualSpinTheTrueCopiedHalfHomeomorph U ρ
    letI : Nonempty V := ⟨J.symm (Classical.choice inferInstance)⟩
    ∃ (G : ActualC30RMarkedSpinLift (A.restrictOpen U Uo)) (K : ActualC30RMarkedSpinLift (A.restrictOpen V Vo)),
      (∀ p y,G.coframe p y=F.coframe (e p) y) ∧
      (∀ p y,K.coframe p y= -F.coframe (e (J p)) y) ∧
      (∀ p q x,G.lift p q x=F.lift (e p) (e q) (e x)) ∧
      ∀ p q x,K.lift p q x=F.lift (e (J p)) (e (J q)) (e (J x)) := by
  intro V Vo J
  let _ : Nonempty V := ⟨J.symm (Classical.choice (inferInstance : Nonempty U))⟩
  obtain ⟨G,gf,gl⟩ := actual_spin_the_original_and_reversed_frames_on_any_literally_registered_half_keep_all_native_quaternions Uo e C chart metric F false
  have gc (p : U) : A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (A.chart p.val) := by
    rw [chart p]
    exact chartCopy p
  have gm (p : U) : A.metric (ρ p.val)=A.metric p.val := (metricCopy p).trans (metric p).symm
  have gb (p : U) (y : SpaceModel) : (A.chart p.val).symm y∈U := by
    rw [chart p]
    change (ActualSpatialMetricAtlas.restrictOpenInclusion U Uo (e.symm ((C.chart (e p)).symm y)))∈U
    rw [ActualSpatialMetricAtlas.restrictOpenInclusion_apply]
    exact (e.symm ((C.chart (e p)).symm y)).property
  obtain ⟨K,kf,kl⟩ := actual_spin_the_same_native_positive_lift_automatically_constructs_its_oppositely_oriented_lift_on_the_genuine_negative_half
    Uo A ρ inv gc gm gb G
  have g (p : U) (y : SpaceModel) : G.coframe p y=F.coframe (e p) y := gf p y
  exact ⟨G,K,g,
    fun p y=>(kf p y).trans (congrArg (fun z=> -z) (g (J p) y)),
    gl,
    fun p q x=>(kl p q x).trans (gl (J p) (J q) (J x))⟩

#print axioms actual_spin_the_two_literal_physical_half_atlases_are_related_by_the_original_reflection_in_every_genuine_chart_and_its_untruncated_inverse
#print axioms actual_spin_the_same_native_positive_lift_automatically_constructs_its_oppositely_oriented_lift_on_the_genuine_negative_half
#print axioms actual_spin_the_genuine_original_and_copied_half_charts_automatically_register_both_physical_spin_lifts_with_one_original_set_of_quaternions
end
end EMClassification.Tod3.SpinEnd
